import Lagrangian132

/-! A signed necessary condition at every repeated coordinate of a layer extremum. -/
noncomputable section
namespace Ratio132
open Filter Finset
open scoped Topology
variable {n : ℕ} {S T p l m : ℝ} {x v : Fin n → ℝ} {g : ℝ → Fin n → ℝ}

def halfDiagonal (p l a : ℝ) := 2/a * (curveSlope p (a^2) - l) / 2

theorem layer_second_limit (hx : x ∈ layer n S T)
    (he : ∀ i, x i ^ (p-1) = l - m*(x i ^ 2)⁻¹)
    (h0 : g 0 = x) (hd : HasDerivAt g v 0) (hl : ∀ᶠ t in 𝓝 0, g t ∈ layer n S T) :
    Tendsto (fun t ↦ (objective p (g t) - objective p x)/t^2)
      (𝓝[≠] 0) (𝓝 (∑ i, halfDiagonal p l (x i) * v i ^ 2)) := by
  have ht (i : Fin n) :
      Tendsto (fun t ↦ (lag p l m (g t i) - lag p l m (x i))/t^2)
        (𝓝[≠] 0) (𝓝 (halfDiagonal p l (x i) * v i ^ 2)) := by
    have hf : ∀ᶠ y in 𝓝 (x i), HasDerivAt (lag p l m) (dLag p l m y) y := by
      filter_upwards [lt_mem_nhds (hx.1 i)] with y hy
      exact lag_deriv p l m hy
    have hz : dLag p l m (x i) = 0 := by
      unfold dLag
      linarith [he i]
    exact quadratic_path hf (lag_second (hx.1 i) (he i)) hz (hasDerivAt_pi.mp hd i)
      (congrFun h0 i)
  have hsum := tendsto_finsetSum (f := fun i t ↦
      (lag p l m (g t i) - lag p l m (x i))/t^2)
    (a := fun i ↦ halfDiagonal p l (x i) * v i ^ 2) univ (fun i _ ↦ ht i)
  apply hsum.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hl] with t h
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, lag_sum h, lag_sum hx]
  ring

theorem swap_sum {i j : Fin n} (hd : i ≠ j) (he : x i = x j) :
    (∑ k, halfDiagonal p l (x k) * (axis i k - axis j k)^2) =
      2 * halfDiagonal p l (x i) := by
  have eq (k : Fin n) : (axis i k - axis j k)^2 = axis i k + axis j k := by
    by_cases hki : k = i
    · subst k
      simp [axis, hd]
    · by_cases hkj : k = j
      · subst k
        simp [axis,hki]
      · simp [axis,hki,hkj]
  simp only [eq,mul_add,sum_add_distrib]
  simp [axis,he,two_mul]

theorem repeated_second (hx : x ∈ layer n S T) (hg : (n : ℝ)^2 < S*T)
    (he : ∀ i, x i ^ (p-1) = l - m*(x i ^ 2)⁻¹)
    {i j : Fin n} (hne : i ≠ j) (heq : x i = x j) :
    (IsMinOn (objective p) (layer n S T) x → l ≤ curveSlope p (x i ^ 2)) ∧
    (IsMaxOn (objective p) (layer n S T) x → curveSlope p (x i ^ 2) ≤ l) := by
  obtain ⟨γ,h0,hd,hl⟩ := layer_swap_path hx hg heq
  have ht := layer_second_limit hx he h0 hd hl
  simp only [Pi.sub_apply,swap_sum hne heq] at ht
  unfold halfDiagonal at ht
  have hp : 0 < 2 / x i := div_pos (by norm_num) (hx.1 i)
  constructor
  · intro hmin
    have h := ge_of_tendsto ht (b := 0) (by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hl] with t h
      exact div_nonneg (sub_nonneg.mpr (hmin h)) (sq_nonneg _))
    by_contra! he'
    have hneg := mul_neg_of_pos_of_neg hp (sub_neg.mpr he')
    linarith
  · intro hmax
    have h := le_of_tendsto ht (b := 0) (by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hl] with t h
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax h)) (sq_nonneg _))
    by_contra! he'
    have hpos := mul_pos hp (sub_pos.mpr he')
    linarith

end Ratio132
