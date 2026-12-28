import Turning132
noncomputable section
open Real Filter Topology Set
namespace Ratio132
variable {a p : ℝ}
theorem lim_A (a : ℝ) : Tendsto (fun t => A a t/t) atTop (𝓝 a) := by
  have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (1-a)).add_const a
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [A, add_div, mul_div_cancel_right₀ _ ht.ne', div_eq_mul_inv]

theorem lim_H (hb : a < 1) : Tendsto (fun t => t/D a t) atTop (𝓝 ((1-a)⁻¹)) := by
  have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul a).add_const (1-a)
  rw [mul_zero, zero_add] at h
  apply (h.inv₀ (sub_pos.mpr hb).ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [D]
  field_simp

theorem lim_num (hb : a < 1) :
    Tendsto (fun t => (A a t-t/D a t)/t) atTop (𝓝 a) := by
  have h := (lim_A a).sub ((lim_H hb).div_atTop tendsto_id)
  rw [sub_zero] at h
  exact h.congr (fun t => (sub_div _ _ _).symm)

theorem edge_limit (ha : 0 < a) (hb : a < 1) (hp : 0 < p) :
    Tendsto (ratio a p) atTop (𝓝 (edge a p)) := by
  have h := (tail_M_pos ha hb hp).sub ((lim_H hb).div_atTop tendsto_id)
  rw [sub_zero] at h
  rw [edge, rpow_sub ha, rpow_one]
  apply ((lim_num hb).div h (rpow_pos_of_pos ha _).ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [ratio, Pi.div_apply, id_eq, ← sub_div, div_div_div_cancel_right₀ ht.ne']

theorem edge_min (ha : 0 < a) (hb : a < 1) (hp : 0 < p)
    (h : RegularProfile a p) (hw : ∀ x > 1, W a p x < 1) :
    ∀ t > 1, edge a p < ratio a p t := by
  have hm : StrictAntiOn (ratio a p) (Ioi 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
    · exact fun _ hx => (turning ha hb h hx).1.continuousWithinAt
    rw [interior_Ioi]
    exact fun x hx => (turning ha hb h hx).2.1 (hw x hx)
  intro t ht
  have htt : t < t+1 := by linarith
  refine lt_of_le_of_lt ?_ (hm ht (ht.trans htt) htt)
  apply le_of_tendsto (edge_limit ha hb hp)
  filter_upwards [eventually_gt_atTop (t+1)] with x hx
  exact (hm (ht.trans htt) ((ht.trans htt).trans hx) hx).le

theorem edge_max (ha : 0 < a) (hb : a < 1) (hp : 0 < p)
    (h : RegularProfile a p) (hw : ∀ x > 1, 1 < W a p x) :
    ∀ t > 1, ratio a p t < edge a p := by
  have hm : StrictMonoOn (ratio a p) (Ioi 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
    · exact fun _ hx => (turning ha hb h hx).1.continuousWithinAt
    rw [interior_Ioi]
    exact fun x hx => (turning ha hb h hx).2.2 (hw x hx)
  intro t ht
  have htt : t < t+1 := by linarith
  refine lt_of_lt_of_le (hm ht (ht.trans htt) htt) ?_
  apply ge_of_tendsto (edge_limit ha hb hp)
  filter_upwards [eventually_gt_atTop (t+1)] with x hx
  exact (hm (ht.trans htt) ((ht.trans htt).trans hx) hx).le
end Ratio132
