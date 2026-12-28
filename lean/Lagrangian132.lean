import Second132

/-! Diagonal entries of the constrained Hessian. -/
noncomputable section
namespace Ratio132
open Filter Finset
open scoped Topology
variable {n : ℕ} {S T p l m a : ℝ} {x : Fin n → ℝ}

def lag (p l m a : ℝ) :=
  (if p = 0 then Real.log a else a ^ p / p) - l*a - m*a⁻¹

def dLag (p l m a : ℝ) := a ^ (p-1) - l + m*(a^2)⁻¹

theorem lag_deriv (p l m : ℝ) (ha : 0 < a) :
    HasDerivAt (lag p l m) (dLag p l m a) a := by
  have h : HasDerivAt (fun z ↦ if p = 0 then Real.log z else z ^ p / p) (a ^ (p-1)) a := by
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, zero_sub, Real.rpow_neg_one]
      exact Real.hasDerivAt_log ha.ne'
    · simp only [if_neg hp]
      have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ha.ne')).div_const p
      rw [mul_div_cancel_left₀ _ hp] at h
      exact h
  unfold lag dLag
  simpa only [mul_one, mul_neg,sub_neg_eq_add] using!
    (h.sub ((hasDerivAt_id' a).const_mul l)).sub ((hasDerivAt_inv ha.ne').const_mul m)

theorem lag_second (ha : 0 < a) (he : a ^ (p-1) = l - m*(a ^ 2)⁻¹) :
    HasDerivAt (dLag p l m) (2/a * (curveSlope p (a^2) - l)) a := by
  have h := ((Real.hasDerivAt_rpow_const (p := p-1) (Or.inl ha.ne')).sub_const l).add
    ((((hasDerivAt_id' a).pow 2).inv (pow_ne_zero 2 ha.ne')).const_mul m)
  have hpow : (a^2) ^ ((p+1)/2-1) = a ^ (p-1) := by
    rw [← Real.rpow_natCast_mul ha.le, Nat.cast_ofNat]
    congr 1
    ring
  have hpow' : a ^ (p-1-1) = a ^ (p-1)/a := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  unfold curveSlope
  rw [hpow]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply, hpow'] at h
  convert! h using 1
  rw [he]
  have hh := ha.ne'
  field_simp
  ring

theorem lag_sum (hx : x ∈ layer n S T) (p l m : ℝ) :
    ∑ i, lag p l m (x i) = objective p x - l*S - m*T := by
  unfold lag objective
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hx.2.1, hx.2.2]

end Ratio132
