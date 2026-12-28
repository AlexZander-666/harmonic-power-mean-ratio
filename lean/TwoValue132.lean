import Statement132

/-! Recover the scalar profile from two positive coordinate levels, and realize it at every scale. -/

noncomputable section
namespace Ratio132
open Finset

variable {n k : ℕ} {x : Fin n → ℝ} {s : Finset (Fin n)} {z t p : ℝ}

/-- The exact proportion for a nonempty proper group lies strictly inside (0,1). -/
theorem two_fraction (hk : 0 < k) (hkn : k < n) :
    0 < (k : ℝ) / n ∧ (k : ℝ) / n < 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast hkn)⟩

private theorem mean_two (f : ℝ → ℝ) (hn : 0 < n) (hs : s.card = k)
    (hx : ∀ i, x i = z * (if i ∈ s then t else 1)) :
    (∑ i, f (x i)) / n =
      (1 - (k : ℝ) / n) * f z + ((k : ℝ) / n) * f (z*t) := by
  have h (i : Fin n) : f (x i) = f z + (if i ∈ s then f (z*t) - f z else 0) := by
    rw [hx i]
    split <;> simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp_rw [h]
  rw [sum_add_distrib, ← sum_filter]
  simp [hs]
  field_simp
  ring

private theorem geom_two (hn : 0 < n) (hs : s.card = k) (hz : 0 < z) (ht : 0 < t)
    (hx : ∀ i, x i = z * (if i ∈ s then t else 1)) :
    (∏ i, x i) ^ (1 / (n : ℝ)) = z * t ^ ((k : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hprod : ∏ i, x i = z ^ n * t ^ k := by
    simp_rw [hx]
    rw [prod_mul_distrib, ← prod_filter]
    simp [hs]
  rw [hprod, Real.mul_rpow (pow_nonneg hz.le n) (pow_nonneg ht.le k),
    ← Real.rpow_natCast_mul hz.le, ← Real.rpow_natCast_mul ht.le, mul_one_div_cancel hn',
    Real.rpow_one, mul_one_div]

/-- Formulas for all three means at the supplied positive scale, including order zero. -/
theorem two_means (p : ℝ) (hk : 0 < k) (hkn : k < n) (hs : s.card = k)
    (hz : 0 < z) (ht : 1 < t) (hx : ∀ i, x i = z * (if i ∈ s then t else 1)) :
    am x = z * A ((k : ℝ) / n) t ∧
    hm x = z * (t / D ((k : ℝ) / n) t) ∧
    pm p x = z * M ((k : ℝ) / n) p t := by
  have hn := hk.trans hkn
  have ht' := zero_lt_one.trans ht
  obtain ⟨ha, hb⟩ := two_fraction hk hkn
  refine ⟨?_, ?_, ?_⟩
  · unfold am A
    rw [mean_two (fun u ↦ u) hn hs hx]
    ring
  · have hne : ¬∃ i, x i = 0 := by
      rintro ⟨i, hi⟩
      rw [hx i] at hi
      split at hi
      · exact (mul_pos hz ht').ne' hi
      · exact (mul_pos hz one_pos).ne' hi
    have hinv : (∑ i, (x i)⁻¹) / n = D ((k : ℝ) / n) t / (z * t) := by
      rw [mean_two (fun u ↦ u⁻¹) hn hs hx, D]
      field_simp
      ring
    rw [hm, if_neg hne, ← inv_div, hinv, inv_div, mul_div_assoc]
  · rw [pm, M]
    split
    · exact geom_two hn hs hz ht' hx
    · rename_i hp
      have hsum : (∑ i, x i ^ p) / n = z ^ p * U ((k : ℝ) / n) p t := by
        rw [mean_two (fun u ↦ u ^ p) hn hs hx, U, Real.mul_rpow hz.le ht'.le]
        ring
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg hz.le p) (U_pos p ha hb ht').le,
        ← Real.rpow_mul hz.le, mul_one_div_cancel hp, Real.rpow_one]

/-- A prescribed shape determines positive, nonconstant data. -/
theorem form_two_pos (hk : 0 < k) (hkn : k < n) (ht : 1 < t) (hf : form k 1 t x) :
    (∀ i, 0 < x i) ∧ ∃ i j, x i ≠ x j := by
  obtain ⟨s, hs, z, hz, hx⟩ := hf
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by rwa [hs])
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin n)).card by simpa [hs] using hkn)
  have ht' := zero_lt_one.trans ht
  constructor
  · intro l
    rw [hx l]
    split <;> positivity
  · refine ⟨i, j, ?_⟩
    rw [hx i, hx j, if_pos hi, if_neg hj]
    exact (mul_lt_mul_of_pos_left ht hz).ne'

/-- Every allowed multiplicity and ratio has a positive nonconstant representative. -/
theorem exists_form_two (hk : 0 < k) (hkn : k < n) (ht : 1 < t) :
    ∃ x : Fin n → ℝ, form k 1 t x ∧ (∀ i, 0 < x i) ∧ ∃ i j, x i ≠ x j := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hkn.le)
  let y := fun i : Fin n ↦ (1 : ℝ) * (if i ∈ s then t else 1)
  have hy : form k 1 t y := ⟨s, hs, 1, one_pos, fun _ ↦ rfl⟩
  exact ⟨y, hy, form_two_pos hk hkn ht hy⟩

/-- A two-level input recovers its positive scale, ratio and high-coordinate count. -/
theorem form_of_two_levels {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    (hx : ∀ i, x i = l ∨ x i = h) (hxv : ∃ i j, x i ≠ x j) :
    let k := (univ.filter (fun i ↦ x i = h)).card
    0 < k ∧ k < n ∧ 1 < h/l ∧ form k 1 (h/l) x := by
  let s := univ.filter (fun i ↦ x i = h)
  obtain ⟨i, j, hij⟩ := hxv
  have hh : ∃ i, x i = h := by
    by_contra! hn
    exact hij (((hx i).resolve_right (hn i)).trans ((hx j).resolve_right (hn j)).symm)
  have hl' : ∃ j, x j = l := by
    by_contra! hn
    exact hij (((hx i).resolve_left (hn i)).trans ((hx j).resolve_left (hn j)).symm)
  obtain ⟨u, hu⟩ := hh
  obtain ⟨v, hv⟩ := hl'
  have hproper : s ⊂ univ :=
    ⟨subset_univ _, fun hsub ↦ hlh.ne (hv.symm.trans (mem_filter.mp (hsub (mem_univ v))).2)⟩
  refine ⟨card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩,
    ?_, (one_lt_div hl).mpr hlh, s, rfl, l, hl, ?_⟩
  · simpa using card_lt_card hproper
  · intro m
    by_cases hm : x m = h
    · simp [s, hm, mul_div_cancel₀ _ hl.ne']
    · have hms : m ∉ s := by simp [s, hm]
      rw [if_neg hms, mul_one]
      exact (hx m).resolve_right hm

/-- The original form has the expected three means at a common positive scale. -/
theorem form_two_means (p : ℝ) (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (hf : form k 1 t x) :
    ∃ z : ℝ, 0 < z ∧ am x = z * A ((k : ℝ) / n) t ∧
      hm x = z * (t / D ((k : ℝ) / n) t) ∧ pm p x = z * M ((k : ℝ) / n) p t := by
  obtain ⟨s, hs, z, hz, hx⟩ := hf
  exact ⟨z, hz, two_means p hk hkn hs hz ht hx⟩

/-- The scalar nonzero denominator condition exactly recovers admissibility of the input. -/
theorem form_two_valid_iff (p : ℝ) (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (hf : form k 1 t x) :
    valid p x ↔ M ((k : ℝ) / n) p t ≠ t / D ((k : ℝ) / n) t := by
  obtain ⟨hpos, hnc⟩ := form_two_pos hk hkn ht hf
  obtain ⟨z, hz, _, hh, hm'⟩ := form_two_means p hk hkn ht hf
  constructor
  · intro hv h
    exact hv.2.2.2 (by rw [hm', hh, h])
  · intro h
    refine ⟨fun i ↦ (hpos i).le, hnc, Or.inr hpos, ?_⟩
    rw [hm', hh]
    exact fun heq ↦ h (mul_left_cancel₀ hz.ne' heq)

/-- Recover the original quotient from the scalar profile on every valid permutation and scale. -/
theorem form_two_value (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (hf : form k 1 t x) (hv : valid p x) : value p x = ratio ((k : ℝ) / n) p t := by
  obtain ⟨z, hz, ha, hh, hm'⟩ := form_two_means p hk hkn ht hf
  have h := (form_two_valid_iff p hk hkn ht hf).mp hv
  rw [value, ha, hh, hm', ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hz.ne', ratio,
    eq_div_iff (sub_ne_zero.mpr h), div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

/-- If the profile is admissible, its value is attained on the original domain. -/
theorem exists_form_two_value (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (h : M ((k : ℝ) / n) p t ≠ t / D ((k : ℝ) / n) t) :
    ∃ x : Fin n → ℝ, form k 1 t x ∧ valid p x ∧ value p x = ratio ((k : ℝ) / n) p t := by
  obtain ⟨y, hy, _⟩ := exists_form_two hk hkn ht
  have hv := (form_two_valid_iff p hk hkn ht hy).mpr h
  exact ⟨y, hy, hv, form_two_value hk hkn ht hy hv⟩

/-- Scalar profile values belong to the original value set whenever the quotient is defined. -/
theorem two_ratio_mem (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (h : M ((k : ℝ) / n) p t ≠ t / D ((k : ℝ) / n) t) :
    ratio ((k : ℝ) / n) p t ∈ values n p := by
  obtain ⟨x, _, hx⟩ := exists_form_two_value hk hkn ht h
  exact ⟨x, hx⟩

/-- Lift the profile to the prescribed scale without assuming its quotient is defined. -/
theorem exists_scaled_two (p : ℝ) (hk : 0 < k) (hkn : k < n) (ht : 1 < t) (hz : 0 < z) :
    ∃ y : Fin n → ℝ, form k 1 t y ∧ (∀ i, 0 < y i) ∧ (∃ i j, y i ≠ y j) ∧
      am y = z * A ((k : ℝ) / n) t ∧ hm y = z * (t / D ((k : ℝ) / n) t) ∧
      pm p y = z * M ((k : ℝ) / n) p t := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hkn.le)
  let y := fun i : Fin n ↦ z * (if i ∈ s then t else 1)
  have hy : form k 1 t y := ⟨s, hs, z, hz, fun _ ↦ rfl⟩
  obtain ⟨hpos, hnc⟩ := form_two_pos hk hkn ht hy
  exact ⟨y, hy, hpos, hnc, two_means p hk hkn hs hz ht (fun _ ↦ rfl)⟩

end Ratio132
