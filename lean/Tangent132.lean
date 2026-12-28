import Sandwich132
import Mathlib.Analysis.Calculus.Implicit

/-! Realizing tangent vectors inside the exact positive layer. -/
noncomputable section
namespace Ratio132
open Filter
open scoped Topology
variable {n : ℕ} {S T : ℝ} {x v : Fin n → ℝ}

def axis (i : Fin n) : Fin n → ℝ := fun j ↦ if j = i then 1 else 0

def dPair (x : Fin n → ℝ) := (dConstraint x true).prod (dConstraint x false)

theorem dPair_axis (x : Fin n → ℝ) (i : Fin n) :
    dPair x (axis i) = (1, -(x i ^ 2)⁻¹) := by
  simp [dPair, dConstraint, axis]

theorem dPair_surj (hx : x ∈ layer n S T) (hg : (n : ℝ)^2 < S*T) :
    (dPair x).range = ⊤ := by
  obtain ⟨i,j,hij⟩ := layer_nonconstant hx hg
  have hn : (x j ^ 2)⁻¹ - (x i ^ 2)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun he ↦ hij ((sq_eq_sq₀ (hx.1 i).le (hx.1 j).le).mp (inv_injective he.symm)))
  apply LinearMap.range_eq_top.mpr
  rintro ⟨a,b⟩
  let c := (b + (x j ^ 2)⁻¹ * a)/((x j ^ 2)⁻¹ - (x i ^ 2)⁻¹)
  refine ⟨c • axis i + (a-c) • axis j, ?_⟩
  change dPair x _ = _
  rw [map_add, map_smul, map_smul, dPair_axis, dPair_axis]
  apply Prod.ext
  · simp
  · change c * (-(x i ^ 2)⁻¹) + (a-c) * (-(x j ^ 2)⁻¹) = b
    have he : c * ((x j ^ 2)⁻¹ - (x i ^ 2)⁻¹) = b + (x j ^ 2)⁻¹ * a :=
      div_mul_cancel₀ _ hn
    linarith

theorem layer_path (hx : x ∈ layer n S T) (hg : (n : ℝ)^2 < S*T)
    (hv : dPair x v = 0) :
    ∃ g : ℝ → Fin n → ℝ, g 0 = x ∧ HasDerivAt g v 0 ∧ ∀ᶠ t in 𝓝 0, g t ∈ layer n S T := by
  let f (y : Fin n → ℝ) := (constraint true y, constraint false y)
  have hf : HasStrictFDerivAt f (dPair x) x :=
    (constraint_strict hx.1 true).prodMk (constraint_strict hx.1 false)
  have hs := dPair_surj hx hg
  let z : (dPair x).ker := ⟨v,hv⟩
  let u (t : ℝ) := t • z
  have hu : u 0 = 0 := zero_smul _ _
  have hd : HasDerivAt u z 0 := by simpa [u] using (hasDerivAt_id' (0 : ℝ)).smul_const z
  let g := hf.implicitFunction f (dPair x) hs (f x) ∘ u
  have h0 : g 0 = x := by
    unfold g
    rw [Function.comp_apply, hu, hf.implicitFunction_apply_image hs]
  have ht := (hf.to_implicitFunction hs).hasFDerivAt
  rw [← hu] at ht
  have hder : HasDerivAt g v 0 := ht.comp_hasDerivAt 0 hd
  refine ⟨g,h0,hder,?_⟩
  have hgx : Tendsto g (𝓝 0) (𝓝 x) := h0 ▸ hder.continuousAt
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    eventually_all.mpr fun i ↦ (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx.1 i))
  have htu : Tendsto (fun t ↦ (f x,u t)) (𝓝 0) (𝓝 (f x,0)) :=
    tendsto_const_nhds.prodMk_nhds (show Tendsto u (𝓝 0) (𝓝 0) from hu ▸ hd.continuousAt)
  filter_upwards [hgx.eventually hpos, htu.eventually (hf.map_implicitFunction_eq hs)]
    with t hp he
  change f (g t) = f x at he
  exact ⟨hp,(congrArg Prod.fst he).trans hx.2.1,(congrArg Prod.snd he).trans hx.2.2⟩

theorem layer_swap_path (hx : x ∈ layer n S T) (hg : (n : ℝ)^2 < S*T)
    {i j : Fin n} (hij : x i = x j) :
    ∃ g : ℝ → Fin n → ℝ, g 0 = x ∧ HasDerivAt g (axis i-axis j) 0 ∧
      ∀ᶠ t in 𝓝 0, g t ∈ layer n S T := by
  apply layer_path hx hg
  rw [map_sub, dPair_axis, dPair_axis, hij, sub_self]

end Ratio132
