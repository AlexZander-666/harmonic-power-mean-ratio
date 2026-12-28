import BoundaryLimit132
import TwoValue132

/-! Nonpositive orders: divergent profiles and witnesses in the original domain. -/
noncomputable section
open Real Filter Topology Set
namespace Ratio132

variable {a p : ℝ} {n : ℕ}

private theorem lim_neg_den (hb : a < 1) (hp : p < 0) :
    Tendsto (fun t ↦ M a p t - t / D a t) atTop (𝓝 ((1-a)^(1/p) - (1-a)⁻¹)) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ p) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hp)
  have hu : Tendsto (U a p) atTop (𝓝 (1-a)) := by
    unfold U
    simpa only [mul_zero, add_zero] using (hpow.const_mul a).const_add (1-a)
  have hm' : Tendsto (M a p) atTop (𝓝 ((1-a)^(1/p))) := by
    unfold M
    simpa only [if_neg hp.ne] using hu.rpow_const (p := 1/p) (Or.inl (sub_pos.mpr hb).ne')
  exact hm'.sub (lim_H hb)

/-- Leading coefficient of the linear divergence at negative orders. -/
theorem ratio_neg_scaled_limit (hb : a < 1) (hp : p < 0)
    (hne : (1-a)^(1/p) - (1-a)⁻¹ ≠ 0) :
    Tendsto (fun t ↦ ratio a p t / t) atTop (𝓝 (a / ((1-a)^(1/p) - (1-a)⁻¹))) := by
  apply ((lim_num hb).div (lim_neg_den hb hp) hne).congr
  intro t
  exact div_right_comm _ _ _

/-- Leading coefficient for the geometric mean branch, which has sublinear growth. -/
theorem ratio_zero_scaled_limit (ha : 0 < a) (hb : a < 1) :
    Tendsto (fun t : ℝ ↦ ratio a 0 t / t ^ (1-a)) atTop (𝓝 a) := by
  have h := ((lim_H hb).div_atTop (tendsto_rpow_atTop ha)).const_sub 1
  rw [sub_zero] at h
  have h' := (lim_num hb).div h one_ne_zero
  rw [div_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht' := (rpow_pos_of_pos ht a).ne'
  simp only [Pi.div_apply, ratio, M, if_true, rpow_sub ht, rpow_one]
  rw [show 1 - t / D a t / t ^ a = (t ^ a - t / D a t) / t ^ a by
    rw [sub_div, div_self ht'], div_div_div_comm]

/-- Orders below -1 diverge to negative infinity on each positive profile. -/
theorem ratio_tendsto_bot (ha : 0 < a) (hb : a < 1) (hp : p < -1) :
    Tendsto (ratio a p) atTop atBot := by
  have hp0 : p < 0 := by linarith
  have he : (-1 : ℝ) < 1/p := (lt_div_iff_of_neg hp0).mpr (by linarith)
  have hd : (1-a)^(1/p) - (1-a)⁻¹ < 0 := by
    rw [sub_neg, ← rpow_neg_one]
    exact rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hb) (by linarith) he
  apply ((ratio_neg_scaled_limit hb hp0 hd.ne).neg_mul_atTop
    (div_neg_of_pos_of_neg ha hd) (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

/-- Orders in (-1,0] diverge to positive infinity on each positive profile. -/
theorem ratio_tendsto_top (ha : 0 < a) (hb : a < 1) (hp : -1 < p) (hp0 : p ≤ 0) :
    Tendsto (ratio a p) atTop atTop := by
  rcases hp0.eq_or_lt with h|h
  · subst p
    apply ((ratio_zero_scaled_limit ha hb).pos_mul_atTop ha
      (tendsto_rpow_atTop (sub_pos.mpr hb))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_mul_cancel₀ _ (rpow_pos_of_pos ht _).ne'
  · have he : 1/p < (-1 : ℝ) := (div_lt_iff_of_neg h).mpr (by linarith)
    have hd : 0 < (1-a)^(1/p) - (1-a)⁻¹ := by
      rw [sub_pos, ← rpow_neg_one]
      exact rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hb) (by linarith) he
    apply ((ratio_neg_scaled_limit hb h hd.ne').pos_mul_atTop
      (div_pos ha hd) (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_mul_cancel₀ _ ht.ne'

private theorem c_profile_mem (hn : 3 ≤ n) (h : RegularProfile (1 / (n : ℝ)) p)
    {t : ℝ} (ht : 1 < t) : ratio (1 / (n : ℝ)) p t ∈ values n p := by
  have hne : M ((↑(1 : ℕ) : ℝ) / n) p t ≠ t / D ((↑(1 : ℕ) : ℝ) / n) t := by
    simpa only [Nat.cast_one] using h t ht
  simpa only [Nat.cast_one] using two_ratio_mem Nat.one_pos (show 1 < n by omega) ht hne

/-- The original value set has no finite lower bound at orders below -1. -/
theorem values_not_bddBelow (hn : 3 ≤ n) (hp : p < -1)
    (h : RegularProfile (1 / (n : ℝ)) p) : ¬ BddBelow (values n p) := by
  have hc : 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 := by
    simpa only [Nat.cast_one] using two_fraction Nat.one_pos (show 1 < n by omega)
  rintro ⟨b, hb⟩
  obtain ⟨t, ht, hlt⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((ratio_tendsto_bot hc.1 hc.2 hp).eventually (eventually_lt_atBot b))).exists
  exact hlt.not_ge (hb (c_profile_mem hn h ht))

/-- The original value set has no finite upper bound at orders in (-1,0]. -/
theorem values_not_bddAbove (hn : 3 ≤ n) (hp : -1 < p) (hp0 : p ≤ 0)
    (h : RegularProfile (1 / (n : ℝ)) p) : ¬ BddAbove (values n p) := by
  have hc : 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 := by
    simpa only [Nat.cast_one] using two_fraction Nat.one_pos (show 1 < n by omega)
  rintro ⟨b, hb⟩
  obtain ⟨t, ht, hgt⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((ratio_tendsto_top hc.1 hc.2 hp hp0).eventually (eventually_gt_atTop b))).exists
  exact hgt.not_ge (hb (c_profile_mem hn h ht))

end Ratio132
