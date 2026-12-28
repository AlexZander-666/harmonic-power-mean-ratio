import Kernel132

/-! The exponential tails of the kernels, and the unconditional shape of the deviation. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132

variable {r : ℝ}

private theorem exp_linear_small {k : ℝ} (hk : k < 0) :
    Tendsto (fun x => exp (k*x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)

private theorem scaled_kernel (r k u : ℝ) :
    J r u / exp (k*u) =
      (exp ((r-k)*u) - (1+r)/2 * exp ((1-k)*u) -
        (1-r)/2 * exp ((-1-k)*u)) / (r^2-1) := by
  simp only [J, cosh_eq, sinh_eq, sub_mul, one_mul, neg_one_mul, Real.exp_sub, div_eq_mul_inv]
  ring

theorem J_tail_lt_one (h : r^2-1 ≠ 0) (hr : r < 1) :
    Tendsto (fun u => J r u / exp u) atTop (𝓝 (1/(2*(1-r)))) := by
  have e : (0 - (1+r)/2 - (1-r)/2*0) / (r^2-1) = 1/(2*(1-r)) := by
    have hr' : 1-r ≠ 0 := (sub_pos.mpr hr).ne'
    field_simp
    ring
  rw [← e]
  have t := (((exp_linear_small (sub_neg.mpr hr)).sub_const ((1+r)/2)).sub
    ((exp_linear_small (show (-1:ℝ)-1 < 0 by norm_num)).const_mul ((1-r)/2))).div_const (r^2-1)
  apply t.congr
  intro x
  simpa only [sub_self, zero_mul, exp_zero, mul_one, one_mul] using (scaled_kernel r 1 x).symm

theorem J_tail_gt_one (hr : 1 < r) :
    Tendsto (fun u => J r u / exp (r*u)) atTop (𝓝 (1/(r^2-1))) := by
  have t := (((exp_linear_small (sub_neg.mpr hr)).const_mul ((1+r)/2)).const_sub 1).sub
    ((exp_linear_small (show -1-r < 0 by linarith)).const_mul ((1-r)/2))
  have t' := t.div_const (r^2-1)
  rw [mul_zero, mul_zero, sub_zero, sub_zero] at t'
  apply t'.congr
  intro x
  simpa only [sub_self, zero_mul, exp_zero] using (scaled_kernel r r x).symm

/-- Subtract the dominant linear term before passing to the limit in the logarithm. -/
private theorem ell_residual {k a b : ℝ} (h : r^2-1 ≠ 0)
    (ha : Tendsto (fun u => J r u / exp (k*u)) atTop (𝓝 a))
    (hb : Tendsto (fun u => J (-r) u / exp u) atTop (𝓝 b))
    (ha' : a ≠ 0) (hb' : b ≠ 0) :
    Tendsto (fun u => ell r u - (k-1)*u) atTop (𝓝 (log (a/b))) := by
  have t := (ha.div hb hb').log (div_ne_zero ha' hb')
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp := (J_pos h hx).ne'
  have hn := (J_pos (neg_ok h) hx).ne'
  simp only [Pi.div_apply, ell, log_div (div_ne_zero hp (exp_ne_zero _))
    (div_ne_zero hn (exp_ne_zero _)), log_div hp (exp_ne_zero _), log_div hn (exp_ne_zero _),
    log_exp]
  ring

theorem ell_tail_lt_one (h : r^2-1 ≠ 0) (hr : 0 < r) (hr' : r < 1) :
    Tendsto (ell r) atTop (𝓝 (log ((1+r)/(1-r)))) := by
  have ha := J_tail_lt_one h hr'
  have hb := J_tail_lt_one (neg_ok h) (by linarith)
  have hp := sub_pos.mpr hr'
  have hn : 0 < 1 - -r := by linarith
  have t := ell_residual (k := 1) h (by simpa using ha) hb
    (a := 1/(2*(1-r))) (by positivity) (by positivity)
  have e : 1/(2*(1-r)) / (1/(2*(1 - -r))) = (1+r)/(1-r) := by
    field_simp
    ring
  simpa only [e, sub_self, zero_mul, sub_zero] using t

theorem ell_tail_gt_one (h : r^2-1 ≠ 0) (hr : 1 < r) :
    Tendsto (fun u => ell r u - (r-1)*u) atTop (𝓝 (log (2/(r-1)))) := by
  have hn : 0 < 1 - -r := by linarith
  have t := ell_residual h (J_tail_gt_one hr) (J_tail_lt_one (neg_ok h) (by linarith))
    (one_div_ne_zero h) (by positivity)
  have e : 1/(r^2-1) / (1/(2*(1 - -r))) = 2/(r-1) := by
    have hp := sub_pos.mpr hr
    field_simp
    ring
  rwa [e] at t

theorem ell_sub_atBot {c : ℝ} (h : r^2-1 ≠ 0) (hr : 0 < r) (hc : 0 < c) (hr' : r < c+1) :
    Tendsto (fun u => ell r u - c*u) atTop atBot := by
  rcases lt_trichotomy r 1 with hlt | he | hgt
  · have t := (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)).atBot_add
      (ell_tail_lt_one h hr hlt)
    apply t.congr
    intro x
    simp only [id_eq]
    ring
  · exact False.elim (h (by rw [he]; norm_num))
  · have hk : r-1-c < 0 := by linarith
    have t := (tendsto_id.const_mul_atTop_of_neg hk).atBot_add (ell_tail_gt_one h hgt)
    apply t.congr
    intro x
    simp only [id_eq]
    ring

theorem ell_sub_atTop {c : ℝ} (h : r^2-1 ≠ 0) (hr : 1 < r) (hr' : c+1 < r) :
    Tendsto (fun u => ell r u - c*u) atTop atTop := by
  have hk : 0 < r-1-c := by linarith
  have t := (tendsto_id.const_mul_atTop hk).atTop_add (ell_tail_gt_one h hr)
  apply t.congr
  intro x
  simp only [id_eq]
  ring

theorem dev_atBot (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) :
    Tendsto (dev r) atTop atBot :=
  ell_sub_atBot (c := 2*r/3) h hr (by positivity) (by linarith)

theorem dev_atTop (h : r^2-1 ≠ 0) (hr3 : 3 < r) :
    Tendsto (dev r) atTop atTop :=
  ell_sub_atTop (c := 2*r/3) h (by linarith) (by linarith)

private theorem dev_nonpos_tail (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) :
    ∀ x > 0, ∃ y > x, dev r y ≤ 0 := by
  intro x _
  exact ((eventually_gt_atTop x).and ((dev_atBot h hr hr3).eventually
    (eventually_le_atBot 0))).exists

private theorem dev_nonneg_tail (h : r^2-1 ≠ 0) (hr3 : 3 < r) :
    ∀ x > 0, ∃ y > x, 0 ≤ dev r y := by
  intro x _
  exact ((eventually_gt_atTop x).and ((dev_atTop h hr3).eventually
    (eventually_ge_atTop 0))).exists

theorem dev_nonpos {u : ℝ} (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) (hu : 0 < u) :
    dev r u ≤ 0 :=
  no_pos_peak (dev_continuousOn h) (dev_zero r).le (dev_nonpos_tail h hr hr3)
    (fun _ hx => (dev_curvature_sign h hx).1.mpr) u hu

theorem dev_nonneg {u : ℝ} (h : r^2-1 ≠ 0) (hr3 : 3 < r) (hu : 0 < u) :
    0 ≤ dev r u :=
  no_neg_valley (dev_continuousOn h) (dev_zero r).ge (dev_nonneg_tail h hr3)
    (fun _ hx => (dev_curvature_sign h hx).2.mpr) u hu

theorem dev_concave_of_lt_three (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) :
    ConcaveOn ℝ (Ici 0) (dev r) :=
  dev_concave h (dev_continuousOn h) (dev_nonpos_tail h hr hr3)

theorem dev_convex_of_three_lt (h : r^2-1 ≠ 0) (hr3 : 3 < r) :
    ConvexOn ℝ (Ici 0) (dev r) :=
  dev_convex h (dev_continuousOn h) (dev_nonneg_tail h hr3)

end Ratio132
