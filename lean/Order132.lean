import Tail132
import Mathlib.Analysis.Convex.Slope

/-! Order comparisons and the explicit orders two and three. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {r s u : ℝ}

/-- The integrating factor reduces comparison of orders to positivity of one kernel. -/
theorem J_order (hr : r^2-1 ≠ 0) (hs : s^2-1 ≠ 0) (hrs : r < s) (hu : 0 < u) :
    J r u < J s u := by
  let g := fun x : ℝ => exp (-s*x) * (J s x - J r x)
  have hg (x : ℝ) : HasDerivAt g (exp (-s*x) * ((s-r) * J r x)) x := by
    have e := ((hasDerivAt_id' x).const_mul (-s)).exp
    apply (e.mul ((hasJ hs x).sub (hasJ hr x))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g
    (fun x => exp (-s*x) * ((s-r) * J r x)) hu
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hp := mul_pos (exp_pos (-s*x)) (mul_pos (sub_pos.mpr hrs) (J_pos hr hx.1))
  rw [he, div_pos_iff_of_pos_right (sub_pos.mpr hu)] at hp
  simp only [g, J_zero, sub_self, mul_zero, sub_zero] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (exp_pos _)).mp hp)

theorem Z_order (hr : r^2-1 ≠ 0) (hs : s^2-1 ≠ 0) (hrs : r < s) (hu : 0 < u) :
    Z r u < Z s u := by
  unfold Z
  have hp := J_pos (neg_ok hr) hu
  have hq := J_pos (neg_ok hs) hu
  rw [div_lt_div_iff₀ hp hq]
  exact mul_lt_mul
    (mul_lt_mul_of_pos_left (J_order hr hs hrs hu) (exp_pos _))
    (J_order (neg_ok hs) (neg_ok hr) (neg_lt_neg hrs) hu).le hq
    (mul_pos (exp_pos _) (J_pos hs hu)).le

theorem Z_pos (hr : r^2-1 ≠ 0) (hu : 0 < u) : 0 < Z r u :=
  div_pos (mul_pos (exp_pos _) (J_pos hr hu)) (J_pos (neg_ok hr) hu)

theorem Z_zero_order (hu : 0 < u) : Z 0 u = exp (-u) := by
  have hj := (J_pos (r := 0) (by norm_num) hu).ne'
  unfold Z
  rw [neg_zero, mul_div_cancel_right₀ _ hj]

theorem Z_two (hu : 0 < u) : Z 2 u = (2*exp u+1)/(exp u+2) := by
  have hn := (J_pos (r := -2) (by norm_num) hu).ne'
  have he := Real.exp_pos u
  rw [Z, div_eq_div_iff hn (by positivity)]
  have h2 : exp (2*u) = (exp u)^2 := by simpa using Real.exp_nat_mul u 2
  simp only [J, cosh_eq, sinh_eq, neg_mul, Real.exp_neg, h2]
  field_simp
  ring

theorem Z_three (hu : 0 < u) : Z 3 u = exp u := by
  have hn := (J_pos (r := -3) (by norm_num) hu).ne'
  have he := Real.exp_pos u
  rw [Z, div_eq_iff hn]
  have h3 : exp (3*u) = (exp u)^3 := by simpa using Real.exp_nat_mul u 3
  simp only [J, cosh_eq, sinh_eq, neg_mul, Real.exp_neg, h3]
  field_simp
  ring

theorem Z_lt_two (h : r^2-1 ≠ 0) (hr : r ≤ 2) (hu : 0 < u) : Z r u < 2 := by
  have ht : Z 2 u < 2 := by
    rw [Z_two hu, div_lt_iff₀ (by positivity)]
    linarith
  rcases hr.eq_or_lt with e | lt
  · rwa [e]
  · exact (Z_order h (by norm_num) lt hu).trans ht

theorem Z_two_atTop : Tendsto (Z 2) atTop (𝓝 2) := by
  have ht := (Real.tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ)))).inv_tendsto_atTop
  have t := (ht.const_mul 3).const_sub 2
  rw [mul_zero, sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Z_two hx]
  change 2 - 3 * (exp x + 2)⁻¹ = _
  have he := exp_pos x
  field_simp
  ring

/-- The logarithm of Z with its continuous value at zero. -/
def zlog (r u : ℝ) := ell r u - u

theorem zlog_zero (r : ℝ) : zlog r 0 = 0 := by simp [zlog, ell, J_zero]

theorem exp_zlog (h : r^2-1 ≠ 0) (hu : 0 < u) : exp (zlog r u) = Z r u := by
  rw [zlog, sub_eq_neg_add, exp_add, ell, exp_sub, exp_log (J_pos h hu),
    exp_log (J_pos (neg_ok h) hu), Z, mul_div_assoc]

theorem zlog_continuousOn (h : r^2-1 ≠ 0) : ContinuousOn (zlog r) (Ici 0) := by
  have e : zlog r = fun x => dev r x + (2*r/3-1)*x := by
    funext x
    unfold zlog dev
    ring
  rw [e]
  exact (dev_continuousOn h).add (continuousOn_const.mul continuousOn_id)

end Ratio132
