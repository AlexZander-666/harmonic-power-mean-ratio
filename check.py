"""Rebuild local Lean modules, check public declarations and replay exact names."""
import hashlib,json,os,re,subprocess,sys
from pathlib import Path
base=Path(__file__).resolve().parent
src=base/'lean'
os.chdir(src)
os.environ['LEAN_NUM_THREADS']='1'
dest=src/'.lake/build/lib/lean'
dest.mkdir(parents=True,exist_ok=True)
deps=src/'.lake/packages'
lean=os.getenv('LEAN','lean')
def require(ok,msg):
    if not ok: raise ValueError(msg)
def git(path,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',path,*args],text=True).strip()
paths=[dest]
for item in json.loads(Path('lake-manifest.json').read_text())['packages']:
    repo=deps/item['name']
    require(item['type']=='git' and git(repo,'rev-parse','HEAD')==item['rev'],item['name'])
    require(not git(repo,'status','--porcelain','-uno'),item['name'])
    paths.append(repo/'.lake/build/lib/lean')
    require(item['name']=='Cli' or paths[-1].is_dir(),'Missing compiled dependency '+item['name'])
    print('dependency',item['name'],item['rev'],flush=True)
os.environ['LEAN_PATH']=os.pathsep.join(str(p) for p in paths)
version=subprocess.check_output([lean,'--version'],text=True).strip()
require('version 4.33.1,' in version,version)
print(version,flush=True)
files={p.stem:p for p in src.glob('*.lean')}
mode=sys.argv[1:] or ['all']
require(mode in (['all'],['build'],['replay']),'Use build followed by replay, or no arguments')
replay=mode==['replay']
require(replay or not any(dest.glob('*.olean')),'Start with a clean project build directory')
done=[]
def compile_one(m):
    if m in done:return
    for i in re.findall(r'^import (\w+)',files[m].read_text(),re.M):
        if i in files: compile_one(i)
        else: require(i=='Mathlib',i)
    done.append(m)
    if replay:return
    print('BUILD',m,hashlib.sha256(files[m].read_bytes()).hexdigest(),flush=True)
    subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(dest/(m+'.olean')),m+'.lean'],check=True)
for m in sorted(files):compile_one(m)
def run(code):
    p=subprocess.run([lean,'-j1','-DwarningAsError=true','--stdin'],text=True,input=code,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,end='',flush=True)
    p.check_returncode()
    return p.stdout
def pins():
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for m in done
            for p in [files[m],dest/(m+'.olean')]}
pinfile=dest/'object-hashes.json'
if replay:
    require(json.loads(pinfile.read_text())==pins(),'Source or object changed before replay')
else:
    defs=[]
    names=[]
    for m in done:
        for kind,name in re.findall(r'^(theorem|def) ([^\s(:]+)',files[m].read_text(),re.M):
            n='Ratio132.'+name
            names.append(n)
            if kind=='def':defs.append(n)
    require(len(names)==len(set(names)) and 'Ratio132.sharp_all' in names,'incomplete declarations')
    code=''.join('import '+m+'\n' for m in done)
    code+='example : ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, Ratio132.Sharp132 n p := Ratio132.sharp_all\n'
    code+='example : Ratio132.Full132 := Ratio132.sharp_all\n'
    code+='set_option pp.fullNames true\nset_option pp.universes false\nset_option pp.proofs false\n'
    for n in names:
        code+=('#print ' if n in defs else '#check @')+n+'\n#print axioms '+n+'\n'
    out=run(code)
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out)
    require([n for n,_ in rows]==names,'missing or duplicate axiom entries')
    for n,ax in rows:
        require(set(a.strip() for a in ax.split(',') if a.strip()) <= {'propext','Classical.choice','Quot.sound'},n)
    print('AUDIT_OK',len(names),'definitions',len(defs),'theorems',len(names)-len(defs),flush=True)
    pinfile.write_text(json.dumps(pins(),sort_keys=True))
    if mode==['build']:sys.exit(0)
for m in done:
    require(m.isidentifier(),m)
    msg=run('import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n  replayFromImports '+chr(96)+m+'\n  IO.println "REPLAY_OK '+m+'"\n')
    require(msg.strip()=='REPLAY_OK '+m,m)
require(json.loads(pinfile.read_text())==pins(),'Source or object changed during replay')
print('KERNEL_OK',len(done))
