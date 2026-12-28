import TwoValues132

/-! Tangent-line Jensen on the reciprocal coordinates, including order zero. -/
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {S T p a b : ℝ} {x : Fin n → ℝ}

def recipObj (p z : ℝ) := if p = 0 then -Real.log z else z ^ (-p)/p
def recipSlope (p z : ℝ) := -(z ^ (-p-1))

theorem recip_deriv (p : ℝ) (ha : 0 < a) :
    HasDerivAt (recipObj p) (recipSlope p a) a := by
  unfold recipObj recipSlope
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, neg_zero, zero_sub, Real.rpow_neg_one]
    exact (Real.hasDerivAt_log ha.ne').neg
  · simp only [if_neg hp]
    have h := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ha.ne')).div_const p
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hp] at h
    exact h

theorem recip_secant (p : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ Set.Ioo a b, recipObj p b - recipObj p a = recipSlope p z * (b-a) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (recipObj p) (recipSlope p) hab
    (fun _ ht ↦ (recip_deriv p (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht ↦ recip_deriv p (ha.trans ht.1))
  exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

theorem recip_slope_inc (hp : -1 < p) (ha : 0 < a) (hab : a < b) :
    recipSlope p a < recipSlope p b :=
  neg_lt_neg (Real.rpow_lt_rpow_of_neg ha hab (by linarith))

theorem recip_slope_dec (hp : p < -1) (ha : 0 < a) (hab : a < b) :
    recipSlope p b < recipSlope p a :=
  neg_lt_neg (Real.rpow_lt_rpow ha.le hab (by linarith))

def recipGap (p a b : ℝ) := recipObj p b - recipObj p a - recipSlope p a * (b-a)

theorem recip_gap_sign (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    (-1 < p → 0 < recipGap p a b) ∧ (p < -1 → recipGap p a b < 0) := by
  unfold recipGap
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z,⟨hz,hz'⟩,he⟩ := recip_secant p hb h
    constructor
    · intro hp
      have hh := mul_lt_mul_of_pos_right (recip_slope_inc hp (hb.trans hz) hz') (sub_pos.mpr h)
      linarith
    · intro hp
      have hh := mul_lt_mul_of_pos_right (recip_slope_dec hp (hb.trans hz) hz') (sub_pos.mpr h)
      linarith
  · obtain ⟨z,⟨hz,_⟩,he⟩ := recip_secant p ha h
    constructor
    · intro hp
      have hh := mul_lt_mul_of_pos_right (recip_slope_inc hp ha hz) (sub_pos.mpr h)
      linarith
    · intro hp
      have hh := mul_lt_mul_of_pos_right (recip_slope_dec hp ha hz) (sub_pos.mpr h)
      linarith

theorem recipObj_inv (p : ℝ) (ha : 0 < a) :
    recipObj p a⁻¹ = if p = 0 then Real.log a else a ^ p / p := by
  simp [recipObj, Real.inv_rpow ha.le, Real.rpow_neg ha.le]

theorem pm_const_pos (hn : 0 < n) (ha : 0 < a) (p : ℝ) :
    pm p (fun _ : Fin n ↦ a) = a := by
  have hn' : 0 < (n : ℝ) := by positivity
  unfold pm
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte, prod_const, card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast_mul ha.le, mul_one_div_cancel hn'.ne', Real.rpow_one]
  · simp only [if_neg hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hn'.ne', ← Real.rpow_mul ha.le,
      mul_one_div_cancel hp, Real.rpow_one]


theorem layer_pm_side (hn : 0 < n) (hx : x ∈ layer n S T) (hne : ∃ i j, x i ≠ x j) :
    (-1 < p → hm x < pm p x) ∧ (p < -1 → pm p x < hm x) := by
  have hT := (strict_layer_gap hx hne).1
  have hn' : 0 < (n : ℝ) := by positivity
  have hh : 0 < hm x := (layer_means hx).2.symm ▸ div_pos hn' hT
  let a := (hm x)⁻¹
  have ha : 0 < a := inv_pos.mpr hh
  have he : ∑ i, ((x i)⁻¹ - a) = 0 := by
    rw [sum_sub_distrib, hx.2.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [a]
    rw [(layer_means hx).2, inv_div, mul_div_cancel₀ _ hn'.ne', sub_self]
  let d (i : Fin n) := recipGap p a (x i)⁻¹
  let z : Fin n → ℝ := fun _ ↦ hm x
  have hz : ∀ i, 0 < z i := fun _ ↦ hh
  have hsum : ∑ i, d i = objective p x - objective p z := by
    unfold d recipGap
    rw [sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun i _ ↦ recipObj_inv p (hx.1 i)
    · exact sum_congr rfl fun _ _ ↦ recipObj_inv p hh
  have hconst : pm p z = hm x := pm_const_pos hn hh p
  obtain ⟨i,j,hij⟩ := hne
  have hk : ∃ k, (x k)⁻¹ ≠ a := by
    by_cases hi : (x i)⁻¹ = a
    · exact ⟨j,fun hj ↦ hij (inv_injective (hi.trans hj.symm))⟩
    · exact ⟨i,hi⟩
  obtain ⟨k,hk⟩ := hk
  have hk' := recip_gap_sign (p := p) ha (inv_pos.mpr (hx.1 k)) hk
  constructor
  · intro hp
    have hs : 0 < ∑ l, d l := by
      refine sum_pos' (fun l _ ↦ ?_) ⟨k,mem_univ k,hk'.1 hp⟩
      by_cases hl : (x l)⁻¹ = a
      · simp [d,hl,recipGap]
      · exact ((recip_gap_sign ha (inv_pos.mpr (hx.1 l)) hl).1 hp).le
    rw [← hconst, ← not_le, ← objective_le_iff_pm_le hn hx.1 hz]
    linarith
  · intro hp
    have hs : 0 < ∑ l, -d l := by
      refine sum_pos' (fun l _ ↦ ?_) ⟨k,mem_univ k,neg_pos.mpr (hk'.2 hp)⟩
      by_cases hl : (x l)⁻¹ = a
      · simp [d,hl,recipGap]
      · exact (neg_pos.mpr ((recip_gap_sign ha (inv_pos.mpr (hx.1 l)) hl).2 hp)).le
    rw [sum_neg_distrib] at hs
    rw [← hconst, ← not_le, ← objective_le_iff_pm_le hn hz hx.1]
    linarith

end Ratio132
