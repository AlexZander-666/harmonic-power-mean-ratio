import Profile132
import Mathlib.Analysis.Calculus.LHopital

/-! The removable center of the two-point profile, including geometric order. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {a p : ℝ}

private def mSlope (a p t : ℝ) := a * (t^p/t) * M a p t / U a p t
private def nSlope (a p t : ℝ) := (1-a)*M a p t + D a t * mSlope a p t - 1

private theorem u_one (a p : ℝ) : U a p 1 = 1 := by simp [U]
private theorem m_one (a p : ℝ) : M a p 1 = 1 := by simp [M, u_one]
private theorem d_one (a : ℝ) : D a 1 = 1 := by simp [D]
private theorem mSlope_one (a p : ℝ) : mSlope a p 1 = a := by
  simp [mSlope, u_one, m_one]
private theorem nSlope_one (a p : ℝ) : nSlope a p 1 = 0 := by
  simp [nSlope, d_one, m_one, mSlope_one]

private theorem d_deriv (a t : ℝ) : HasDerivAt (D a) (1-a) t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (1-a)).const_add a

private theorem mSlope_deriv (p : ℝ) (ha : 0 < a) (hb : a < 1) :
    HasDerivAt (mSlope a p) (a*(1-a)*(p-1)) 1 := by
  have h1 := Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)
  have h2 := (h1.div (hasDerivAt_id' 1) one_ne_zero).const_mul a
  have h3 := h2.mul (hasM p ha hb zero_lt_one)
  apply (h3.div (hasU a p zero_lt_one) (by rw [u_one]; norm_num)).congr_deriv
  simp only [Pi.mul_apply, Pi.div_apply, m_one, u_one, one_rpow]
  ring

private theorem nSlope_deriv (p : ℝ) (ha : 0 < a) (hb : a < 1) :
    HasDerivAt (nSlope a p) (a*(1-a)*(p+1)) 1 := by
  have h := ((hasM p ha hb zero_lt_one).const_mul (1-a)).add
    ((d_deriv a 1).mul (mSlope_deriv p ha hb))
  apply (h.sub_const 1).congr_deriv
  rw [mSlope_one, m_one, d_one, u_one, one_rpow]
  ring

/-- The numerator of Y has a double zero at one whenever p differs from -1. -/
theorem Y_center (p : ℝ) (ha : 0 < a) (hb : a < 1) :
    Tendsto (Y a p) (𝓝[>] 1) (𝓝 (a*(1-a)*(p+1)/2)) := by
  let f := fun t => D a t * M a p t - t
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (nSlope a p x) x :=
    ((d_deriv a x).mul (hasM p ha hb hx)).sub (hasDerivAt_id' x)
  have hf1 : f 1 = 0 := by simp [f, d_one, m_one]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  change Tendsto (fun x => f x / (x-1)^2) _ _
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := nSlope a p) (g' := fun x => 2*(x-1))
    ?_ (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hf x (zero_lt_one.trans (mem_Ioi.mp hx))
  · simpa using! ((hasDerivAt_id' x).sub_const 1).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (sub_pos.mpr (mem_Ioi.mp hx)).ne'
  · simpa only [hf1] using ((hf 1 zero_lt_one).continuousAt.continuousWithinAt (s := Ioi 1)).tendsto
  · simpa using (ht.sub_const 1).pow 2
  · have hs := ((nSlope_deriv p ha hb).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)).div_const 2
    apply hs.congr
    intro x
    rw [slope_def_field, nSlope_one, sub_zero, ← div_div, div_right_comm]

/-- No global regularity hypothesis is needed: Y has a nonzero limit for p ≠ -1. -/
theorem ratio_center (ha : 0 < a) (hb : a < 1) (hp : p ≠ -1) :
    Tendsto (ratio a p) (𝓝[>] 1) (𝓝 (2/(p+1))) := by
  have hp' : p+1 ≠ 0 := by intro h; apply hp; linarith
  have hb' := sub_pos.mpr hb
  have hn : a*(1-a)*(p+1)/2 ≠ 0 := by positivity
  have hy := Y_center p ha hb
  have h := (tendsto_const_nhds (x := a*(1-a))).div hy hn
  have he : a*(1-a)/(a*(1-a)*(p+1)/2) = 2/(p+1) := by field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, hy.eventually_ne hn] with x hx hne
  have hx1 := mem_Ioi.mp hx
  apply (ratio_eq p ha hb hx1 ?_).symm
  intro eq
  have hd := (D_pos ha hb (zero_lt_one.trans hx1)).ne'
  apply hne
  rw [Y, eq, mul_div_cancel₀ _ hd, sub_self, zero_div]

end Ratio132
