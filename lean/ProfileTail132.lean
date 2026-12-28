import Threshold132
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open Real Filter Topology
namespace Ratio132
variable {a p : ℝ}
private theorem small_power {q : ℝ} (hq : q < 0) :
    Tendsto (fun t : ℝ => t^q) atTop (𝓝 0) := by
  simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hq)

theorem tail_U_pos (a : ℝ) (hp : 0 < p) :
    Tendsto (fun t : ℝ => U a p t/t^p) atTop (𝓝 a) := by
  have H := ((tendsto_rpow_neg_atTop hp).const_mul (1-a)).add_const a
  rw [mul_zero, zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [rpow_neg ht.le, U, add_div, mul_div_cancel_right₀ _ (rpow_pos_of_pos ht p).ne', div_eq_mul_inv]

theorem tail_M_pos (ha : 0 < a) (hb : a < 1) (hp : 0 < p) :
    Tendsto (fun t : ℝ => M a p t/t) atTop (𝓝 (a^(1/p))) := by
  apply ((tail_U_pos a hp).rpow_const (p:=1/p) (Or.inl ha.ne')).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [div_rpow (U_pos p ha hb ht).le (rpow_pos_of_pos ht _).le, ← rpow_mul ht.le,
      mul_one_div_cancel hp.ne', rpow_one, M, if_neg hp.ne']

theorem tail_C_gt_one (a : ℝ) (hp : 1 < p) :
    Tendsto (fun t : ℝ => C a p t/t^p) atTop (𝓝 (a*(2-a))) := by
  have h := (((small_power (sub_neg.mpr hp)).const_mul ((1-a)^2)).add
    ((tendsto_rpow_neg_atTop (show 0 < p by linarith)).const_mul ((1-a)*(1+a)))).add_const
      (a*(2-a)) |>.add ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (a^2))
  simp only [mul_zero, add_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [rpow_sub ht, rpow_one, rpow_neg ht.le, C]
  have := (rpow_pos_of_pos ht p).ne'
  field_simp
  ring

theorem tail_C_lt_one (a : ℝ) (hp : p < 1) :
    Tendsto (fun t : ℝ => C a p t/t) atTop (𝓝 ((1-a)^2)) := by
  have h := ((((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ((1-a)*(1+a))).const_add
    ((1-a)^2)).add ((small_power (sub_neg.mpr hp)).const_mul (a*(1+(1-a))))).add
      ((small_power (show p-2 < 0 by linarith)).const_mul (a^2))
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [rpow_sub ht, rpow_one, rpow_sub ht, rpow_two, C]
  field_simp

private theorem t_unit : Tendsto (fun t : ℝ => 1+t⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_add 1

theorem W_tail_gt_one (ha : 0 < a) (hb : a < 1) (hp : 1 < p) :
    Tendsto (W a p) atTop (𝓝 ((2-a)*a^(1/p))) := by
  have hp0 : 0 < p := by linarith
  have h := ((tail_C_gt_one a hp).mul (tail_M_pos ha hb hp0)).div
    ((tail_U_pos a hp0).mul t_unit) (by positivity)
  rw [mul_one, mul_assoc, mul_div_cancel_left₀ _ ha.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have := (rpow_pos_of_pos ht p).ne'
  simp only [Pi.div_apply, W]
  field_simp

theorem W_tail_neg (hb : a < 1) (hp : p < 0) :
    Tendsto (W a p) atTop (𝓝 ((1-a)^(1+1/p))) := by
  have hb0 := sub_pos.mpr hb
  have hU : Tendsto (U a p) atTop (𝓝 (1-a)) := by
    unfold U
    simpa only [U, mul_zero, add_zero] using ((small_power hp).const_mul a).const_add (1-a)
  have hM : Tendsto (M a p) atTop (𝓝 ((1-a)^(1/p))) := by
    unfold M
    simpa only [M, if_neg hp.ne] using hU.rpow_const (p:=1/p) (Or.inl hb0.ne')
  have h := ((tail_C_lt_one a (show p < 1 by linarith)).mul hM).div
    (hU.mul t_unit) (by positivity)
  rw [mul_one, sq, mul_assoc, mul_div_cancel_left₀ _ hb0.ne'] at h
  rw [rpow_add hb0, rpow_one]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply, W]
  field_simp

theorem W_tail_mid (ha : 0 < a) (hb : a < 1) (hp : 0 ≤ p) (hp' : p < 1) :
    Tendsto (W a p) atTop atTop := by
  have hm : Tendsto (M a p) atTop atTop := by
    rcases hp.eq_or_lt with h|h
    · subst p
      unfold M
      simpa only [M, if_true] using (tendsto_rpow_atTop ha)
    · have hh := (tail_M_pos ha hb h).pos_mul_atTop (rpow_pos_of_pos ha (1/p))
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact div_mul_cancel₀ _ ht.ne'
  have hC := (tail_C_lt_one a hp').div t_unit one_ne_zero
  rw [div_one] at hC
  have hh := hC.pos_mul_atTop (pow_pos (sub_pos.mpr hb) 2)
    ((tendsto_rpow_atTop (sub_pos.mpr hp')).comp hm)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [W_eq p ha hb ht]
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp
end Ratio132
