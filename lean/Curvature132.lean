import Profile132
import Mathlib.Tactic.NormNum

/-! The exponential kernels, their positivity and the curvature test. -/
noncomputable section
open Real
namespace Ratio132

def J (r u : ℝ) := (exp (r*u) - cosh u - r*sinh u)/(r^2-1)
def Z (p u : ℝ) := exp (-u) * J p u / J (-p) u
def ell (r u : ℝ) := log (J r u) - log (J (-r) u)
def dev (r u : ℝ) := ell r u - 2*r/3*u

variable {r u : ℝ}

theorem neg_ok (h : r^2-1 ≠ 0) : (-r)^2-1 ≠ 0 := by rwa [neg_sq]

theorem hasJ (h : r^2-1 ≠ 0) (u : ℝ) :
    HasDerivAt (J r) (r*J r u + sinh u) u := by
  have he := ((hasDerivAt_id' u).const_mul r).exp
  have h1 := (he.sub (Real.hasDerivAt_cosh u)).sub ((Real.hasDerivAt_sinh u).const_mul r)
  apply (h1.div_const (r^2-1)).congr_deriv
  unfold J
  field_simp
  ring

theorem J_zero (r : ℝ) : J r 0 = 0 := by simp [J]

theorem J_pos (h : r^2-1 ≠ 0) (hu : 0 < u) : 0 < J r u := by
  let g := fun x : ℝ => exp (-r*x) * J r x
  have hg : ∀ x, HasDerivAt g (exp (-r*x) * sinh x) x := by
    intro x
    have hx := ((hasDerivAt_id' x).const_mul (-r)).exp
    apply (hx.mul (hasJ h x)).congr_deriv
    ring
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope g (fun x => exp (-r*x) * sinh x)
    hu (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have H := mul_pos (exp_pos (-r*x)) (sinh_pos_iff.mpr hx.1)
  rw [hs, div_pos_iff_of_pos_right (sub_pos.mpr hu)] at H
  simp only [g, J_zero, mul_zero, sub_zero] at H
  exact (mul_pos_iff_of_pos_left (exp_pos _)).mp H

theorem J_complement (h : r^2-1 ≠ 0) (u : ℝ) :
    J r u * (cosh u - r*sinh u) - sinh u ^ 2 = -(exp (r*u))*J (-r) u := by
  have he : exp (r*u)*exp (-(r*u)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [J, neg_mul, neg_sq]
  field_simp
  linear_combination he - Real.cosh_sq_sub_sinh_sq u

theorem has_logJ (h : r^2-1 ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun x => log (J r x)) (r + sinh u / J r u) u := by
  have hj := (J_pos h hu).ne'
  apply ((hasJ h u).log hj).congr_deriv
  field_simp

theorem second_logJ (h : r^2-1 ≠ 0) (hu : 0 < u) :
    HasDerivAt (deriv (fun x => log (J r x))) (-(exp (r*u))*J (-r) u / (J r u)^2) u := by
  have hh := ((Real.hasDerivAt_sinh u).div (hasJ h u) (J_pos h hu).ne').const_add r
  apply HasDerivAt.congr_of_eventuallyEq (hh.congr_deriv ?_)
  · filter_upwards [eventually_gt_nhds hu] with x hx
    exact (has_logJ h hx).deriv
  · apply congrArg (fun v : ℝ => v / J r u ^ 2)
    linear_combination J_complement h u

theorem has_dev (h : r^2-1 ≠ 0) (hu : 0 < u) :
    HasDerivAt (dev r)
      (deriv (fun x => log (J r x)) u - deriv (fun x => log (J (-r) x)) u - 2*r/3) u := by
  have d := ((has_logJ h hu).sub (has_logJ (neg_ok h) hu)).sub
    ((hasDerivAt_id' u).const_mul (2*r/3))
  apply d.congr_deriv
  rw [(has_logJ h hu).deriv,(has_logJ (neg_ok h) hu).deriv, mul_one]

theorem exp_deviation (h : r^2-1 ≠ 0) (hu : 0 < u) :
    exp (-3 * dev r u) = exp (r*u)/exp (-r*u) * (J (-r) u/J r u)^3 := by
  have he : -3 * dev r u =
      r*u - (-r*u) + ((3 : ℕ) : ℝ)*(log (J (-r) u)-log (J r u)) := by
    unfold dev ell
    norm_num
    ring
  rw [he, exp_add, exp_sub, exp_nat_mul, exp_sub, exp_log (J_pos (neg_ok h) hu),
    exp_log (J_pos h hu)]

theorem has_second_dev (h : r^2-1 ≠ 0) (hu : 0 < u) :
    HasDerivAt (deriv (dev r))
      ((exp (-r*u) * J r u / (J (-r) u)^2) * (1 - exp (-3 * dev r u))) u := by
  have hh := ((second_logJ h hu).sub (second_logJ (neg_ok h) hu)).sub
    (hasDerivAt_const u (2*r/3))
  apply HasDerivAt.congr_of_eventuallyEq (hh.congr_deriv ?_)
  · filter_upwards [eventually_gt_nhds hu] with x hx
    exact (has_dev h hx).deriv
  · rw [exp_deviation h hu, neg_neg]
    have hp := (J_pos h hu).ne'
    have hn := (J_pos (neg_ok h) hu).ne'
    have he := exp_ne_zero (-r*u)
    field_simp
    ring

theorem dev_curvature_sign (h : r^2-1 ≠ 0) (hu : 0 < u) :
    (0 < deriv (deriv (dev r)) u ↔ 0 < dev r u) ∧
    (deriv (deriv (dev r)) u < 0 ↔ dev r u < 0) := by
  have hk := div_pos (mul_pos (exp_pos (-r*u)) (J_pos h hu)) (pow_pos (J_pos (neg_ok h) hu) 2)
  rw [(has_second_dev h hu).deriv]
  constructor
  · rw [mul_pos_iff_of_pos_left hk, sub_pos, Real.exp_lt_one_iff]
    constructor <;> intro hx <;> linarith
  · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hk, neg_pos, sub_neg, Real.one_lt_exp_iff]
    constructor <;> intro hx <;> linarith

theorem N₂_kernel (a : ℝ) (h : r^2-1 ≠ 0) (hu : 0 < u) :
    N₂ a r (exp u) =
      2*(1-r^2)*(exp u)^2*(exp u)^r*J (-r) u*((1-a)-a*Z r u) := by
  have hj := (J_pos (neg_ok h) hu).ne'
  have hs : J (-r) u * ((1-a)-a*Z r u) =
      J (-r) u * (1-a) - a*exp (-u)*J r u := by
    unfold Z
    field_simp
  rw [mul_assoc _ (J (-r) u), hs]
  unfold N₂
  rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u r]
  simp only [J, cosh_eq, sinh_eq, neg_mul, neg_sq, Real.exp_neg]
  have he := exp_ne_zero (r*u)
  have he' := exp_ne_zero u
  field_simp
  ring

end Ratio132
