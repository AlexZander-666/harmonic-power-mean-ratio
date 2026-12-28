import Shape132
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! The two sharp zero-face inequalities, with equality conditions. -/
noncomputable section
namespace Ratio132
open Finset

variable {n : ℕ} {p : ℝ} {x : Fin n → ℝ}

private theorem has_pos_coord (hx : valid p x) : ∃ i, 0 < x i := by
  by_contra! h
  obtain ⟨i, j, hij⟩ := hx.2.1
  exact hij ((le_antisymm (h i) (hx.1 i)).trans (le_antisymm (h j) (hx.1 j)).symm)

private theorem scale_lt (hn : 3 ≤ n) (hp : 0 < p) (hx : valid p x) (hz : ∃ i, x i = 0)
    {k : ℝ} (hk : 0 < k) :
    (value p x < edge (k / n) p ↔ ((∑ i, x i) / k) ^ p < (∑ i, x i ^ p) / k) ∧
    (edge (k / n) p < value p x ↔ (∑ i, x i ^ p) / k < ((∑ i, x i) / k) ^ p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha := div_pos hk hn'
  obtain ⟨i, hi⟩ := has_pos_coord hx
  have hs : 0 < ∑ i, x i := sum_pos' (fun j _ ↦ hx.1 j) ⟨i, mem_univ _, hi⟩
  have ht : 0 < ∑ i, x i ^ p := sum_pos' (fun j _ ↦ Real.rpow_nonneg (hx.1 j) _)
    ⟨i, mem_univ _, Real.rpow_pos_of_pos hi _⟩
  have he : 0 < edge (k / n) p := Real.rpow_pos_of_pos ha _
  have hs' := div_pos hs hk
  have ht' := div_pos ht hk
  have hm' : 0 < ((∑ i, x i ^ p) / k) ^ (1 / p) := Real.rpow_pos_of_pos ht' _
  have hval : value p x = edge (k / n) p * (((∑ i, x i) / k) /
      (((∑ i, x i ^ p) / k) ^ (1 / p))) := by
    rw [value, hm, if_pos hz, sub_zero, sub_zero, am, pm, if_neg hp.ne',
      show (∑ i, x i ^ p) / n = (k / n) * ((∑ i, x i ^ p) / k) by field_simp,
      Real.mul_rpow ha.le ht'.le, edge, Real.rpow_sub ha, Real.rpow_one,
      div_mul_div_comm, show (k / n) * ((∑ i, x i) / k) = (∑ i, x i) / n by field_simp]
  rw [hval, mul_lt_iff_lt_one_right he, lt_mul_iff_one_lt_right he, div_lt_one hm',
    one_lt_div hm', one_div, Real.lt_rpow_inv_iff_of_pos hs'.le ht'.le hp,
    Real.rpow_inv_lt_iff_of_pos ht'.le hs'.le hp]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem lt_sum_of_not_single (hx : valid p x) (hf : ¬form 1 0 1 x) (i : Fin n)
    (hi : 0 < x i) : x i < ∑ j, x j := by
  have hj : ∃ j, j ≠ i ∧ 0 < x j := by
    by_contra! hz
    apply hf
    refine ⟨{i}, card_singleton _, x i, hi, ?_⟩
    intro j
    by_cases h : j = i
    · simp [h]
    · simp [h, le_antisymm (hz j h) (hx.1 j)]
  obtain ⟨j, hji, hpos⟩ := hj
  rw [← sum_erase_add _ _ (mem_univ i)]
  exact lt_add_of_pos_left _ (sum_pos' (fun l _ ↦ hx.1 l)
    ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, hpos⟩)

private theorem c_strict (hn : 3 ≤ n) (hp : 0 < p) (hx : valid p x) (hz : ∃ i, x i = 0)
    (hf : ¬form 1 0 1 x) :
    (1 < p → edge (1 / (n : ℝ)) p < value p x) ∧
    (p < 1 → value p x < edge (1 / (n : ℝ)) p) := by
  let S := ∑ i, x i
  obtain ⟨i, hi⟩ := has_pos_coord hx
  have hs : 0 < S := hi.trans (lt_sum_of_not_single hx hf i hi)
  have hpow (u : ℝ) (hu : 0 < u) : u ^ p = u * u ^ (p-1) := by
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  have hsum : S ^ p = ∑ j, x j * S ^ (p-1) := by
    rw [← sum_mul]
    exact hpow S hs
  have h := scale_lt hn hp hx hz (k := 1) one_pos
  simp only [div_one] at h
  constructor
  · intro h1
    apply h.2.mpr
    rw [hsum]
    have hlt (j : Fin n) (hj : 0 < x j) : x j ^ p < x j * S ^ (p-1) := by
      rw [hpow _ hj]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hj.le (lt_sum_of_not_single hx hf j hj) (sub_pos.mpr h1)) hj
    refine sum_lt_sum ?_ ⟨i, mem_univ _, hlt i hi⟩
    intro j _
    rcases (hx.1 j).eq_or_lt with hzj | hj
    · simp [← hzj, Real.zero_rpow hp.ne']
    · exact (hlt j hj).le
  · intro h1
    apply h.1.mpr
    rw [hsum]
    have hlt (j : Fin n) (hj : 0 < x j) : x j * S ^ (p-1) < x j ^ p := by
      rw [hpow _ hj]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hj (lt_sum_of_not_single hx hf j hj) (sub_neg.mpr h1)) hj
    refine sum_lt_sum ?_ ⟨i, mem_univ _, hlt i hi⟩
    intro j _
    rcases (hx.1 j).eq_or_lt with hzj | hj
    · simp [← hzj, Real.zero_rpow hp.ne']
    · exact (hlt j hj).le

/-- The c bound on every zero face, including necessity of the single-positive form. -/
theorem zero_face_c (hn : 3 ≤ n) (hp : 0 < p) (hp1 : p ≠ 1) (hx : valid p x)
    (hz : ∃ i, x i = 0) :
    (1 < p → edge (1 / (n : ℝ)) p ≤ value p x) ∧
    (p < 1 → value p x ≤ edge (1 / (n : ℝ)) p) ∧
    (value p x = edge (1 / (n : ℝ)) p ↔ form 1 0 1 x) := by
  by_cases hf : form 1 0 1 x
  · have h := (form_c_edge hn hp hf).2
    exact ⟨fun _ ↦ h.ge, fun _ ↦ h.le, iff_of_true h hf⟩
  · have h := c_strict hn hp hx hz hf
    refine ⟨fun h1 ↦ (h.1 h1).le, fun h1 ↦ (h.2 h1).le, iff_of_false ?_ hf⟩
    rcases hp1.lt_or_gt with h1 | h1
    · exact (h.2 h1).ne
    · exact (h.1 h1).ne'

private theorem support_strict (hn : 3 ≤ n) (hp : 0 < p) (hx : valid p x)
    {s : Finset (Fin n)} (hs : s.card < n) (hsub : ∀ i, i ∉ s → x i = 0)
    (hf : ¬form s.card 0 1 x) :
    (1 < p → value p x < edge ((s.card : ℝ) / n) p) ∧
    (p < 1 → edge ((s.card : ℝ) / n) p < value p x) := by
  obtain ⟨i, hi⟩ := has_pos_coord hx
  have his : i ∈ s := by_contra fun h ↦ hi.ne' (hsub i h)
  have hk : 0 < s.card := card_pos.mpr ⟨i, his⟩
  have hkr : (0 : ℝ) < s.card := by exact_mod_cast hk
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin n)).card by simpa using hs)
  have hvar : ∃ j ∈ s, ∃ l ∈ s, x j ≠ x l := by
    by_contra! h
    apply hf
    refine ⟨s, rfl, x i, hi, ?_⟩
    intro l
    by_cases hl : l ∈ s
    · simp [hl, h l hl i his]
    · simp [hl, hsub l hl]
  have hw : ∀ l ∈ s, (0 : ℝ) < 1 / (s.card : ℝ) := fun _ _ ↦ one_div_pos.mpr hkr
  have h1 : (∑ _l ∈ s, (1 : ℝ) / s.card) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hkr.ne']
  have hmem : ∀ l ∈ s, x l ∈ Set.Ici 0 := fun l _ ↦ hx.1 l
  have hmean (f : Fin n → ℝ) (hzero : ∀ l, l ∉ s → f l = 0) :
      (∑ l ∈ s, ((1 : ℝ) / s.card) • f l) = (∑ l, f l) / s.card := by
    have heq : ∑ l ∈ s, f l = ∑ l, f l :=
      sum_subset (subset_univ s) (fun l _ ↦ hzero l)
    simp only [smul_eq_mul]
    rw [← mul_sum, heq, one_div, div_eq_mul_inv, mul_comm]
  have hmeanx := hmean x hsub
  have hmeanp := hmean (fun l ↦ x l ^ p) (fun l hl ↦ by rw [hsub l hl, Real.zero_rpow hp.ne'])
  have h := scale_lt hn hp hx ⟨j, hsub j hj⟩ hkr
  constructor
  · intro h1p
    apply h.1.mpr
    have H := (strictConvexOn_rpow h1p).map_sum_lt hw h1 hmem hvar
    rw [hmeanx, hmeanp] at H
    exact H
  · intro h1p
    apply h.2.mpr
    have H := (Real.strictConcaveOn_rpow hp h1p).lt_map_sum hw h1 hmem hvar
    rw [hmeanx, hmeanp] at H
    exact H

/-- Jensen's bound and equality criterion on any proper set containing the positive support. -/
theorem zero_face_support (hn : 3 ≤ n) (hp : 0 < p) (hp1 : p ≠ 1) (hx : valid p x)
    {s : Finset (Fin n)} (hs : s.card < n) (hsub : ∀ i, i ∉ s → x i = 0) :
    (1 < p → value p x ≤ edge ((s.card : ℝ) / n) p) ∧
    (p < 1 → edge ((s.card : ℝ) / n) p ≤ value p x) ∧
    (value p x = edge ((s.card : ℝ) / n) p ↔ form s.card 0 1 x) := by
  by_cases hf : form s.card 0 1 x
  · obtain ⟨i, hi⟩ := has_pos_coord hx
    have his : i ∈ s := by_contra fun h ↦ hi.ne' (hsub i h)
    have h := (form_zero_edge (card_pos.mpr ⟨i, his⟩) hs hp hf).2
    exact ⟨fun _ ↦ h.le, fun _ ↦ h.ge, iff_of_true h hf⟩
  · have h := support_strict hn hp hx hs hsub hf
    refine ⟨fun h1 ↦ (h.1 h1).le, fun h1 ↦ (h.2 h1).le, iff_of_false ?_ hf⟩
    rcases hp1.lt_or_gt with h1 | h1
    · exact (h.2 h1).ne'
    · exact (h.1 h1).ne

/-- Removing just one zero coordinate yields the d bound with the exact equality shape. -/
theorem zero_face_d (hn : 3 ≤ n) (hp : 0 < p) (hp1 : p ≠ 1) (hx : valid p x)
    (hz : ∃ i, x i = 0) :
    (1 < p → value p x ≤ edge (1 - 1 / (n : ℝ)) p) ∧
    (p < 1 → edge (1 - 1 / (n : ℝ)) p ≤ value p x) ∧
    (value p x = edge (1 - 1 / (n : ℝ)) p ↔ form (n-1) 0 1 x) := by
  obtain ⟨j, hj⟩ := hz
  let s := (univ : Finset (Fin n)).erase j
  have hs : s.card = n - 1 := by simp [s]
  have hsub : ∀ l, l ∉ s → x l = 0 := by
    intro l hl
    have heq : l = j := by simpa [s] using hl
    exact heq.symm ▸ hj
  have h := zero_face_support hn hp hp1 hx (s := s) (by omega) hsub
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hs, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_div, div_self hn'] at h
  exact h

/-- Nonnegative data with both a positive and a zero coordinate are admissible for all p > 0. -/
theorem zero_face_valid (hp : 0 < p) (hx : ∀ i, 0 ≤ x i)
    (hz : ∃ i, x i = 0) (hpos : ∃ i, 0 < x i) : valid p x := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hz
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hum : 0 < ∑ l, x l ^ p := sum_pos' (fun l _ ↦ Real.rpow_nonneg (hx l) _)
    ⟨i, mem_univ _, Real.rpow_pos_of_pos hi _⟩
  refine ⟨hx, ⟨i, j, by rw [hj]; exact hi.ne'⟩, Or.inl hp, ?_⟩
  rw [pm, if_neg hp.ne', hm, if_pos (show ∃ l, x l = 0 from ⟨j, hj⟩)]
  exact (Real.rpow_pos_of_pos (div_pos hum (by positivity : 0 < (n : ℝ))) _).ne'

/-- Complete zero-face bounds from the input coordinates, before assuming validity. -/
theorem zero_face_bounds (hn : 3 ≤ n) (hp : 0 < p) (hp1 : p ≠ 1)
    (hx : ∀ i, 0 ≤ x i) (hz : ∃ i, x i = 0) (hpos : ∃ i, 0 < x i) :
    let c := 1 / (n : ℝ)
    let d := 1 - c
    valid p x ∧
    (1 < p → edge c p ≤ value p x ∧ value p x ≤ edge d p) ∧
    (p < 1 → edge d p ≤ value p x ∧ value p x ≤ edge c p) ∧
    (value p x = edge c p ↔ form 1 0 1 x) ∧
    (value p x = edge d p ↔ form (n-1) 0 1 x) := by
  have hv := zero_face_valid hp hx hz hpos
  obtain ⟨hc, hc', hec⟩ := zero_face_c hn hp hp1 hv hz
  obtain ⟨hd, hd', hed⟩ := zero_face_d hn hp hp1 hv hz
  exact ⟨hv, fun h ↦ ⟨hc h, hd h⟩, fun h ↦ ⟨hd' h, hc' h⟩, hec, hed⟩

end Ratio132
