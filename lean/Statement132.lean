import Domain132

/- The assertion below is a specification. No theorem of type Full132 is assumed. -/
noncomputable section
namespace Ratio132
open Set
def gamma (a : ℝ) : ℝ := Real.log (1/a) / Real.log (2-a)
def edge (a p : ℝ) : ℝ := a ^ (1-1/p)
def inside (a p t : ℝ) : ℝ := (t-1)*C a p t/(t^(p+1)-1)
def root (a p t : ℝ) : Prop := 1 < t ∧ C a p t * M a p t ^ (1-p) = t+1
def onlyRoot (a p t : ℝ) : Prop := root a p t ∧ ∀ v, root a p v → v = t
def form {n : ℕ} (k : ℕ) (l h : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ ∃ z : ℝ, 0 < z ∧
    ∀ i, x i = z * (if i ∈ s then h else l)
def lower (n : ℕ) (p z : ℝ) (F : (Fin n → ℝ) → Prop) : Prop :=
  IsLeast (values n p) z ∧ ∀ x : Fin n → ℝ, valid p x → (value p x = z ↔ F x)
def upper (n : ℕ) (p z : ℝ) (F : (Fin n → ℝ) → Prop) : Prop :=
  IsGreatest (values n p) z ∧ ∀ x : Fin n → ℝ, valid p x → (value p x = z ↔ F x)
def Sharp132 (n : ℕ) (p : ℝ) : Prop :=
  let c := 1 / (n : ℝ)
  let d := 1 - c
  let lc := lower n p (edge c p) (form 1 0 1)
  let uc := upper n p (edge c p) (form 1 0 1)
  let ud := upper n p (edge d p) (form (n-1) 0 1)
  let idLow := ∃ t, onlyRoot d p t ∧ lower n p (inside d p t) (form (n-1) 1 t)
  let idHigh := ∃ t, onlyRoot d p t ∧ upper n p (inside d p t) (form (n-1) 1 t)
  let icLow := ∃ t, onlyRoot c p t ∧ lower n p (inside c p t) (form 1 1 t)
  (1 < gamma d ∧ gamma d < 2 ∧ 2 < gamma c) ∧
  (p < -1 → (¬ BddBelow (values n p)) ∧ idHigh) ∧
  (p = -1 → values n p = ∅) ∧
  (-1 < p ∧ p ≤ 0 → idLow ∧ ¬ BddAbove (values n p)) ∧
  (0 < p ∧ p < 1 → idLow ∧ uc) ∧
  (p = 1 → values n p = {1}) ∧
  (1 < p ∧ p < gamma d → lc ∧ idHigh) ∧
  (gamma d ≤ p ∧ p ≤ gamma c → lc ∧ ud) ∧
  (gamma c < p → icLow ∧ ud)
def Full132 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, Sharp132 n p
end Ratio132
