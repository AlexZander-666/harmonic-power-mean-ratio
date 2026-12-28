import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Local verification of the two-value profiles. The analytic reduction from arbitrary
tuples to these profiles is separate. All real powers used below have positive base
under the stated hypotheses. The geometric branch is defined at order zero.
-/
noncomputable section
namespace Ratio132

def D (a t : ℝ) := a + (1-a)*t
def A (a t : ℝ) := 1-a + a*t
def U (a p t : ℝ) := 1-a + a*t^p
def M (a p t : ℝ) := if p = 0 then t^a else (U a p t) ^ (1/p)
def C (a p t : ℝ) :=
  (1-a)^2*t + (1-a)*(1+a) + a*(1+(1-a))*t^p + a^2*(t^p/t)
def W (a p t : ℝ) := C a p t * M a p t / (U a p t * (t+1))
def Y (a p t : ℝ) := (D a t*M a p t-t)/(t-1)^2
def ratio (a p t : ℝ) := (A a t - t/D a t)/(M a p t - t/D a t)

/-- t² times the six-term sum. The t² factor is positive. -/
def N₂ (a p t : ℝ) :=
  -2*(1-a)*t^2 + a*(p-1)*t^p + (1-a)*(p+1)*t^p*t -
    a*(p+1)*t^p*t^2 + (1-a)*(1-p)*t^p*t^3 + 2*a*(t^p)^2*t

variable {a p t : ℝ}

theorem layer_eq (a t : ℝ) : A a t * D a t - t = a*(1-a)*(t-1)^2 := by
  unfold A D
  ring

theorem D_pos (ha : 0 < a) (hb : a < 1) (ht : 0 < t) : 0 < D a t := by
  unfold D
  have := sub_pos.mpr hb
  positivity

theorem U_pos (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) : 0 < U a p t := by
  unfold U
  have := sub_pos.mpr hb
  positivity

theorem C_pos (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) : 0 < C a p t := by
  unfold C
  have := sub_pos.mpr hb
  positivity

theorem M_pos (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) : 0 < M a p t := by
  unfold M
  have := U_pos p ha hb ht
  split <;> positivity

theorem W_pos (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) : 0 < W a p t := by
  unfold W
  exact div_pos (mul_pos (C_pos p ha hb ht) (M_pos p ha hb ht))
    (mul_pos (U_pos p ha hb ht) (by linarith))

theorem M_pow (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) :
    (M a p t)^p = U a p t := by
  by_cases h : p = 0
  · subst p
    simp [U]
  · rw [M, if_neg h, ← Real.rpow_mul (U_pos p ha hb ht).le]
    rw [div_mul_cancel₀ _ h, Real.rpow_one]

theorem W_eq (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) :
    W a p t = C a p t * (M a p t)^(1-p)/(t+1) := by
  rw [Real.rpow_sub (M_pos p ha hb ht), M_pow p ha hb ht, Real.rpow_one]
  unfold W
  rw [← div_div, mul_div_assoc]

theorem ratio_eq (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 1 < t)
    (h : M a p t ≠ t/D a t) : ratio a p t = a*(1-a)/Y a p t := by
  have hd := (D_pos ha hb (by linarith : 0 < t)).ne'
  have h1 := (sub_pos.mpr ht).ne'
  have h2 : D a t * M a p t - t ≠ 0 := by
    rw [mul_comm, sub_ne_zero]
    exact fun hz => h ((eq_div_iff hd).mpr hz)
  have h3 := sub_ne_zero.mpr h
  unfold ratio Y
  rw [div_div_eq_mul_div, ← layer_eq]
  apply (div_eq_div_iff h3 h2).mpr
  field_simp


theorem hasU (a p : ℝ) (ht : 0 < t) :
    HasDerivAt (U a p) (a * (p * (t^p/t))) t := by
  have h := (Real.hasDerivAt_rpow_const (x:=t) (p:=p) (Or.inl ht.ne'))
  rw [Real.rpow_sub_one ht.ne'] at h
  exact (h.const_mul a).const_add (1-a)

theorem hasM (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) :
    HasDerivAt (M a p) (a * (t^p/t) * M a p t / U a p t) t := by
  unfold M
  by_cases hp : p = 0
  · subst p
    have h := Real.hasDerivAt_rpow_const (x:=t) (p:=a) (Or.inl ht.ne')
    rw [Real.rpow_sub_one ht.ne'] at h
    simp only [if_true, U, Real.rpow_zero]
    apply h.congr_deriv
    rw [mul_one, sub_add_cancel, div_one]
    ring
  · have hu := (U_pos p ha hb ht).ne'
    have h := (hasU a p ht).rpow_const (p:=1/p) (Or.inl hu)
    rw [Real.rpow_sub_one hu] at h
    simp only [if_neg hp]
    apply h.congr_deriv
    field_simp

theorem isolation (a p t : ℝ) (ht : t ≠ 0) :
    (2 * D a t - (t-1)*(1-a)) * U a p t - a*(t-1)*D a t*(t^p/t) = C a p t := by
  unfold C D U
  field_simp
  ring

theorem hasY (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 1 < t) :
    HasDerivAt (Y a p) ((t+1)*(1-W a p t)/(t-1)^3) t := by
  have ht0 : 0 < t := by linarith
  have ht1 := (sub_pos.mpr ht).ne'
  have hu := (U_pos p ha hb ht0).ne'
  have hp : t + 1 ≠ 0 := by linarith
  have hd : HasDerivAt (D a) (1-a) t := by
    have h0 := ((hasDerivAt_id' t).const_mul (1-a)).const_add a
    rw [mul_one] at h0
    exact h0
  have hn := (hd.mul (hasM p ha hb ht0)).sub (hasDerivAt_id' t)
  have he := ((hasDerivAt_id' t).sub_const 1).pow 2
  have hh := hn.div he (by exact pow_ne_zero 2 ht1)
  apply hh.congr_deriv
  simp only [W, ← isolation a p t ht0.ne', Nat.cast_ofNat, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

theorem stationary_iff (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 1 < t) :
    deriv (Y a p) t = 0 ↔ W a p t = 1 := by
  rw [(hasY p ha hb ht).deriv]
  have h : t+1 ≠ 0 := by linarith
  have h' := pow_ne_zero 3 (sub_pos.mpr ht).ne'
  rw [div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp [h, h', eq_comm]

theorem stationary_identity (a p t : ℝ) (ht : t ≠ 0) :
    D a t * (t+1) * U a p t - t * C a p t = a*(1-a)*(t-1)*(t*t^p-1) := by
  unfold C U D
  field_simp
  ring

theorem stationary_value (ha : 0 < a) (hb : a < 1) (ht : 1 < t)
    (h : M a p t ≠ t/D a t) (hw : W a p t = 1) :
    ratio a p t = (t-1)*C a p t/(t*t^p-1) := by
  have ht0 : 0 < t := by linarith
  have ht1 := (sub_pos.mpr ht).ne'
  have hc := (C_pos p ha hb ht0).ne'
  have hB := (sub_pos.mpr hb).ne'
  have hA := ha.ne'
  have hu : U a p t * (t+1) ≠ 0 := (mul_pos (U_pos p ha hb ht0) (by linarith)).ne'
  rw [W, div_eq_iff hu, one_mul] at hw
  have hm : M a p t = (t+1)*U a p t/C a p t := by
    apply (eq_div_iff hc).mpr
    rw [mul_comm, hw, mul_comm]
  have hd : D a t*M a p t - t = a*(1-a)*(t-1)*(t*t^p-1)/C a p t := by
    rw [hm, ← stationary_identity a p t ht0.ne']
    field_simp

  rw [ratio_eq p ha hb ht h, Y, hd]
  have he : t*t^p-1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_div] at hd
    apply h
    rw [eq_div_iff (D_pos ha hb ht0).ne', mul_comm]
    exact sub_eq_zero.mp hd
  field_simp

def Cp (a p t : ℝ) :=
  (1-a)^2 + a*(1+(1-a))*(p*(t^p/t)) + a^2*((p*(t^p/t)*t - t^p)/t^2)

theorem hasC (a p : ℝ) (ht : 0 < t) :
    HasDerivAt (C a p) (Cp a p t) t := by
  have hx := Real.hasDerivAt_rpow_const (x:=t) (p:=p) (Or.inl ht.ne')
  rw [Real.rpow_sub_one ht.ne'] at hx
  have h1 := ((hasDerivAt_id' t).const_mul ((1-a)^2)).add_const ((1-a)*(1+a))
  have h2 := hx.const_mul (a*(1+(1-a)))
  have h3 := (hx.div (hasDerivAt_id' t) ht.ne').const_mul (a^2)
  apply ((h1.add h2).add h3).congr_deriv
  simp only [Cp, mul_one]

theorem six_term_identity (a p t : ℝ) (ht : t ≠ 0) :
    t^2*((t+1)*(U a p t * Cp a p t + (1-p)*a*(t^p/t)*C a p t) -
      U a p t * C a p t) = a*(1-a)*N₂ a p t := by
  unfold Cp C N₂ U
  field_simp
  ring

theorem hasLogW (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (W a p x))
      (a*(1-a)*N₂ a p t/(t^2*(t+1)*C a p t*U a p t)) t := by
  have hu := (U_pos p ha hb ht).ne'
  have hm := (M_pos p ha hb ht).ne'
  have hc := (C_pos p ha hb ht).ne'
  have h1 : t+1 ≠ 0 := by linarith
  have hC := (hasC a p ht).log hc
  have hM := (hasM p ha hb ht).log hm
  have hU := (hasU a p ht).log hu
  have hT := ((hasDerivAt_id' t).add_const 1).log h1
  have hh := (hC.add hM).sub (hU.add hT)
  apply HasDerivAt.congr_of_eventuallyEq (hh.congr_deriv ?_)
  · filter_upwards [eventually_gt_nhds ht] with x hx
    have hu' := (U_pos p ha hb hx).ne'
    have hm' := (M_pos p ha hb hx).ne'
    have hc' := (C_pos p ha hb hx).ne'
    have h1' : x+1 ≠ 0 := by linarith
    simp only [W, Real.log_div (mul_ne_zero hc' hm') (mul_ne_zero hu' h1'),
      Real.log_mul hc' hm', Real.log_mul hu' h1', Pi.add_apply, Pi.sub_apply]
  · rw [← six_term_identity a p t ht.ne']
    field_simp
    ring

end Ratio132
