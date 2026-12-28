import ProfileTail132
noncomputable section
open Filter Topology Set Real
namespace Ratio132
variable {a p t r : ℝ}
def RegularProfile (a p : ℝ) : Prop := ∀ t > 1, M a p t ≠ t / D a t

theorem turning (ha : 0 < a) (hb : a < 1) (h : RegularProfile a p) (ht : 1 < t) :
    ContinuousAt (ratio a p) t ∧
    (W a p t < 1 → deriv (ratio a p) t < 0) ∧
    (1 < W a p t → 0 < deriv (ratio a p) t) := by
  have he : ratio a p =ᶠ[𝓝 t] (fun x => a*(1-a)/Y a p x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact ratio_eq p ha hb hx (h x hx)
  have hy : Y a p t ≠ 0 := by
    apply div_ne_zero _ (pow_ne_zero _ (sub_pos.mpr ht).ne')
    rw [mul_comm, sub_ne_zero]
    exact fun e => h t ht ((eq_div_iff (D_pos ha hb (by linarith : 0 < t)).ne').mpr e)
  have hd := ((hasDerivAt_const t (a*(1-a))).div (hasY p ha hb ht) hy).congr_of_eventuallyEq he
  refine ⟨hd.continuousAt, ?_⟩
  rw [hd.deriv]
  have hy' := sq_pos_of_ne_zero hy
  have hk := mul_pos ha (sub_pos.mpr hb)
  have ht1 : 0 < t+1 := by linarith
  have ht2 := pow_pos (sub_pos.mpr ht) 3
  constructor
  · intro hw
    apply div_neg_of_neg_of_pos _ hy'
    have hh := div_pos (mul_pos ht1 (sub_pos.mpr hw)) ht2
    nlinarith [mul_pos hk hh]
  · intro hw
    apply div_pos _ hy'
    have hh := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht1 (sub_neg.mpr hw)) ht2
    nlinarith [mul_neg_of_pos_of_neg hk hh]

theorem root_value (ha : 0 < a) (hb : a < 1) (h : RegularProfile a p) (hr : root a p r) :
    ratio a p r = inside a p r := by
  have hp : 0 < r := lt_trans zero_lt_one hr.1
  have hw : W a p r = 1 := by
    rw [W_eq p ha hb hp, hr.2, div_self (by linarith : r+1 ≠ 0)]
  rw [stationary_value ha hb hr.1 (h r hr.1) hw, inside, rpow_add hp, rpow_one, mul_comm (r^p)]

theorem profile_min (ha : 0 < a) (hb : a < 1) (h : RegularProfile a p)
    (hr : root a p r) (hl : ∀ x > 1, x < r → W a p x < 1)
    (hu : ∀ x > r, 1 < W a p x) (ht : 1 < t) (hne : t ≠ r) :
    inside a p r < ratio a p t := by
  rw [← root_value ha hb h hr]
  rcases hne.lt_or_gt with H|H
  · have hm : StrictAntiOn (ratio a p) (Icc t r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc t r)
      · exact fun _ hx => (turning ha hb h (ht.trans_le hx.1)).1.continuousWithinAt
      rw [interior_Icc]
      exact fun x hx => (turning ha hb h (ht.trans hx.1)).2.1 (hl x (ht.trans hx.1) hx.2)
    exact hm (left_mem_Icc.mpr H.le) (right_mem_Icc.mpr H.le) H
  · have hm : StrictMonoOn (ratio a p) (Icc r t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc r t)
      · exact fun _ hx => (turning ha hb h (hr.1.trans_le hx.1)).1.continuousWithinAt
      rw [interior_Icc]
      exact fun x hx => (turning ha hb h (hr.1.trans hx.1)).2.2 (hu x hx.1)
    exact hm (left_mem_Icc.mpr H.le) (right_mem_Icc.mpr H.le) H

theorem profile_max (ha : 0 < a) (hb : a < 1) (h : RegularProfile a p)
    (hr : root a p r) (hl : ∀ x > 1, x < r → 1 < W a p x)
    (hu : ∀ x > r, W a p x < 1) (ht : 1 < t) (hne : t ≠ r) :
    ratio a p t < inside a p r := by
  rw [← root_value ha hb h hr]
  rcases hne.lt_or_gt with H|H
  · have hm : StrictMonoOn (ratio a p) (Icc t r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc t r)
      · exact fun _ hx => (turning ha hb h (ht.trans_le hx.1)).1.continuousWithinAt
      rw [interior_Icc]
      exact fun x hx => (turning ha hb h (ht.trans hx.1)).2.2 (hl x (ht.trans hx.1) hx.2)
    exact hm (left_mem_Icc.mpr H.le) (right_mem_Icc.mpr H.le) H
  · have hm : StrictAntiOn (ratio a p) (Icc r t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc r t)
      · exact fun _ hx => (turning ha hb h (hr.1.trans_le hx.1)).1.continuousWithinAt
      rw [interior_Icc]
      exact fun x hx => (turning ha hb h (hr.1.trans hx.1)).2.1 (hu x hx.1)
    exact hm (left_mem_Icc.mpr H.le) (right_mem_Icc.mpr H.le) H
end Ratio132
