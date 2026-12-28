import Boundary132
import Mathlib.Analysis.Calculus.LHopital

/-! Endpoint limits for the exponential kernels and the global curvature conclusion. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132

variable {r : ℝ}

/-- The leading quadratic term is independent of the order. -/
theorem J_quadratic (h : r^2-1 ≠ 0) :
    Tendsto (fun u => J r u / u^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have tx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let d := fun u => r * J r u + sinh u
  let dd := fun u => r * d u + cosh u
  have hd (u : ℝ) : HasDerivAt d (dd u) u :=
    ((hasJ h u).const_mul r).add (Real.hasDerivAt_sinh u)
  have hd0 : d 0 = 0 := by simp [d, J_zero]
  have hdd : ContinuousAt dd 0 :=
    ((hd 0).continuousAt.const_mul r).add (Real.hasDerivAt_cosh 0).continuousAt
  have hdd0 : dd 0 = 1 := by simp [dd, hd0]
  have lim : Tendsto (fun u => d u / (2*u)) (𝓝[>] 0) (𝓝 (1/2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := dd) (g' := fun _ => 2)
      (Eventually.of_forall hd) (Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun _ => by norm_num) ?_ ?_ ?_
    · simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    · simpa only [hd0] using (hd 0).continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
    · simpa using tx.const_mul (2 : ℝ)
    · simpa only [hdd0] using (hdd.continuousWithinAt (s := Ioi 0)).tendsto.div_const 2
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := d) (g' := fun x => 2*x)
    (Eventually.of_forall (hasJ h)) (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ lim
  · simpa using! (hasDerivAt_id' x).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (ne_of_gt (mem_Ioi.mp hx))
  · simpa only [J_zero] using ((hasJ h 0).continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  · simpa using tx.pow 2

theorem J_ratio_zero (h : r^2-1 ≠ 0) :
    Tendsto (fun u => J r u / J (-r) u) (𝓝[>] 0) (𝓝 1) := by
  have t := (J_quadratic h).div (J_quadratic (neg_ok h)) (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/2 ≠ 0)] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (mem_Ioi.mp hx).ne') _ _

theorem Z_zero_right (h : r^2-1 ≠ 0) :
    Tendsto (Z r) (𝓝[>] 0) (𝓝 1) := by
  have tx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold Z
  simp_rw [mul_div_assoc]
  have te : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (-(0:ℝ))).comp tx.neg
  simpa using te.mul (J_ratio_zero h)

theorem dev_continuousOn (h : r^2-1 ≠ 0) : ContinuousOn (dev r) (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with e | hp
  · subst x
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, dev_zero]
    have tx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have t := ((J_ratio_zero h).log one_ne_zero).sub (tx.const_mul (2*r/3))
    rw [log_one, mul_zero, sub_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact congrArg (fun a => a - 2*r/3*x) (Real.log_div
      (J_pos h (mem_Ioi.mp hx)).ne' (J_pos (neg_ok h) (mem_Ioi.mp hx)).ne')
  · exact (has_dev h hp).continuousAt.continuousWithinAt

end Ratio132
