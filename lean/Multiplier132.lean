import Regular132
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! Exact multiplier equation for a nonconstant positive layer. -/
noncomputable section
namespace Ratio132
open Finset Filter
open scoped Topology

variable {n : ℕ} {S T p : ℝ} {x : Fin n → ℝ}

def constraint (b : Bool) (x : Fin n → ℝ) : ℝ :=
  if b then ∑ i, x i else ∑ i, (x i)⁻¹

def dConstraint (x : Fin n → ℝ) (b : Bool) : (Fin n → ℝ) →L[ℝ] ℝ :=
  if b then ∑ i, ContinuousLinearMap.proj i
  else ∑ i, (-(x i ^ 2)⁻¹) • ContinuousLinearMap.proj i

def dObjective (p : ℝ) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, (x i ^ (p-1)) • ContinuousLinearMap.proj i

theorem constraint_strict (hx : ∀ i, 0 < x i) (b : Bool) :
    HasStrictFDerivAt (constraint b) (dConstraint x b) x := by
  unfold constraint
  cases b
  · simp only [dConstraint, Bool.false_eq_true, ↓reduceIte]
    apply HasStrictFDerivAt.fun_sum
    intro i _
    exact (hasStrictDerivAt_inv (hx i).ne').comp_hasStrictFDerivAt x
      (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) i x)
  · simp only [dConstraint, ↓reduceIte]
    apply HasStrictFDerivAt.fun_sum
    intro i _
    exact hasStrictFDerivAt_apply i x

theorem objective_strict (hx : ∀ i, 0 < x i) (p : ℝ) :
    HasStrictFDerivAt (objective p) (dObjective p x) x := by
  unfold objective dObjective
  apply HasStrictFDerivAt.fun_sum
  intro i _
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, zero_sub, Real.rpow_neg_one]
    exact (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) i x).log (hx i).ne'
  · simp only [if_neg hp]
    have h := (Real.hasStrictDerivAt_rpow_const (p := p) (Or.inl (hx i).ne')).div_const p
    rw [mul_div_cancel_left₀ _ hp] at h
    exact h.comp_hasStrictFDerivAt x (hasStrictFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) i x)

theorem layer_local_extr (hx : x ∈ layer n S T)
    (he : IsExtrOn (objective p) (layer n S T) x) :
    IsLocalExtrOn (objective p) {y | ∀ b, constraint b y = constraint b x} x := by
  have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    eventually_all.mpr fun i ↦ (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx.1 i))
  have hl : ∀ᶠ y in 𝓝[{y | ∀ b, constraint b y = constraint b x}] x, y ∈ layer n S T := by
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hpos]
      with y hy hp
    exact ⟨hp, (hy true).trans hx.2.1, (hy false).trans hx.2.2⟩
  rcases he with he | he
  · exact Or.inl (hl.mono fun _ hy ↦ he hy)
  · exact Or.inr (hl.mono fun _ hy ↦ he hy)

theorem layer_multiplier (hx : x ∈ layer n S T) (hgap : (n : ℝ)^2 < S*T)
    (he : IsExtrOn (objective p) (layer n S T) x) :
    ∃ l m : ℝ, ∀ i, x i ^ (p-1) = l - m*(x i ^ 2)⁻¹ := by
  obtain ⟨a, c, hne, h⟩ := (layer_local_extr hx he).exists_multipliers_of_hasStrictFDerivAt
    (constraint_strict hx.1) (objective_strict hx.1 p)
  have hh (i : Fin n) : a true - a false*(x i ^ 2)⁻¹ + c*(x i ^ (p-1)) = 0 := by
    have hi := DFunLike.congr_fun h (fun j ↦ if j = i then (1 : ℝ) else 0)
    simp [dConstraint, dObjective] at hi
    linarith
  have hc : c ≠ 0 := by
    intro hz
    have ha := layer_regular hx hgap (a := a true) (b := a false)
      (fun i ↦ by simpa [hz] using hh i)
    exact hne (Prod.ext (funext fun b ↦ by cases b <;> [exact ha.2; exact ha.1]) hz)
  refine ⟨-(a true)/c, -(a false)/c, fun i ↦ ?_⟩
  rw [div_mul_eq_mul_div, ← sub_div, eq_div_iff hc]
  linarith [hh i]

end Ratio132
