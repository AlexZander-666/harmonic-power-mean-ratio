import Statement132

/-! Feasibility and exact values on every constant positive support of intermediate size. -/

noncomputable section
namespace Ratio132
open Finset

variable {n k : ℕ} {p : ℝ} {x : Fin n → ℝ}

private theorem sum_on_support (s : Finset (Fin n)) (z : ℝ) :
    (∑ i : Fin n, if i ∈ s then z else 0) = (s.card : ℝ) * z := by
  rw [← Finset.sum_filter]
  simp

/-- A constant positive support of size k realizes the corresponding edge, at every scale. -/
theorem form_zero_edge (hk : 0 < k) (hkn : k < n) (hp : 0 < p) (hf : form k 0 1 x) :
    valid p x ∧ value p x = edge ((k : ℝ) / n) p := by
  obtain ⟨s, hs, z, hz, hx⟩ := hf
  have he (i : Fin n) : x i = if i ∈ s then z else 0 := by
    rw [hx i]
    split <;> simp
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by rwa [hs])
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Fin n)).card by simpa [hs] using hkn)
  have hxi : x i = z := by simp [he, hi]
  have hxj : x j = 0 := by simp [he, hj]
  have hh : hm x = 0 := if_pos ⟨j, hxj⟩
  have hn : 0 < n := hk.trans hkn
  have ha : 0 < (k : ℝ) / n := by positivity
  have ham : am x = ((k : ℝ) / n) * z := by
    unfold am
    simp_rw [he]
    rw [sum_on_support, hs]
    ring
  have hexp (l : Fin n) : x l ^ p = if l ∈ s then z ^ p else 0 := by
    rw [he l]
    split <;> simp [Real.zero_rpow hp.ne']
  have hpm : pm p x = ((k : ℝ) / n) ^ (1/p) * z := by
    rw [pm, if_neg hp.ne']
    simp_rw [hexp]
    rw [sum_on_support, hs, show (k : ℝ) * z ^ p / n = (k : ℝ) / n * z ^ p by ring,
      Real.mul_rpow ha.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
      mul_one_div_cancel hp.ne', Real.rpow_one]
  constructor
  · refine ⟨?_, ⟨i, j, ?_⟩, Or.inl hp, ?_⟩
    · intro l
      rw [he l]
      split
      · exact hz.le
      · exact le_rfl
    · rw [hxi, hxj]
      exact hz.ne'
    · rw [hpm, hh]
      exact (mul_pos (Real.rpow_pos_of_pos ha _) hz).ne'
  · rw [value, ham, hh, hpm, sub_zero, sub_zero, mul_div_mul_right _ _ hz.ne',
      edge, Real.rpow_sub ha, Real.rpow_one]

/-- Every intermediate support size occurs in the domain for a positive exponent. -/
theorem exists_zero_edge (hk : 0 < k) (hkn : k < n) (hp : 0 < p) :
    ∃ x : Fin n → ℝ, form k 0 1 x ∧ valid p x ∧ value p x = edge ((k : ℝ) / n) p := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa using hkn.le)
  let y := fun i : Fin n ↦ (1 : ℝ) * (if i ∈ s then 1 else 0)
  have hy : form k 0 1 y := ⟨s, hs, 1, one_pos, fun _ ↦ rfl⟩
  exact ⟨y, hy, form_zero_edge hk hkn hp hy⟩

/-- The order-one branch includes a valid sample for every n in the problem. -/
theorem one_values (hn : 3 ≤ n) : values n 1 = {1} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_singleton_iff.mpr (one_value hx)
  · intro hz
    obtain ⟨x, _, hx, _⟩ := exists_zero_edge Nat.one_pos (show 1 < n by omega) (p := 1) one_pos
    exact ⟨x, hx, (one_value hx).trans (Set.mem_singleton_iff.mp hz).symm⟩

private theorem d_fraction (hn : 3 ≤ n) : (((n - 1 : ℕ) : ℝ) / n) = 1 - 1 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_div, div_self hn']

/-- All single-positive tuples, including arbitrary permutation and positive scale. -/
theorem form_c_edge (hn : 3 ≤ n) (hp : 0 < p) (hf : form 1 0 1 x) :
    valid p x ∧ value p x = edge (1 / (n : ℝ)) p := by
  simpa only [Nat.cast_one] using form_zero_edge Nat.one_pos (by omega) hp hf

/-- All single-zero tuples with the other coordinates equal and positive. -/
theorem form_d_edge (hn : 3 ≤ n) (hp : 0 < p) (hf : form (n - 1) 0 1 x) :
    valid p x ∧ value p x = edge (1 - 1 / (n : ℝ)) p := by
  simpa only [d_fraction hn] using form_zero_edge (by omega) (by omega) hp hf

/-- A witness at the edge corresponding to one positive coordinate. -/
theorem exists_c_edge (hn : 3 ≤ n) (hp : 0 < p) :
    ∃ x : Fin n → ℝ, form 1 0 1 x ∧ valid p x ∧ value p x = edge (1 / (n : ℝ)) p := by
  simpa only [Nat.cast_one] using exists_zero_edge Nat.one_pos (show 1 < n by omega) hp

/-- A witness at the edge corresponding to one zero coordinate. -/
theorem exists_d_edge (hn : 3 ≤ n) (hp : 0 < p) :
    ∃ x : Fin n → ℝ, form (n-1) 0 1 x ∧ valid p x ∧ value p x = edge (1 - 1 / (n : ℝ)) p := by
  simpa only [d_fraction hn] using
    exists_zero_edge (show 0 < n - 1 by omega) (show n - 1 < n by omega) hp

/-- The c endpoint is attained for every positive order, even when it is not extremal. -/
theorem c_edge_mem (hn : 3 ≤ n) (hp : 0 < p) : edge (1 / (n : ℝ)) p ∈ values n p := by
  obtain ⟨x, _, hx⟩ := exists_c_edge hn hp
  exact ⟨x, hx⟩

/-- The d endpoint is attained for every positive order, even when it is not extremal. -/
theorem d_edge_mem (hn : 3 ≤ n) (hp : 0 < p) : edge (1 - 1 / (n : ℝ)) p ∈ values n p := by
  obtain ⟨x, _, hx⟩ := exists_d_edge hn hp
  exact ⟨x, hx⟩

end Ratio132
