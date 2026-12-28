import Profile132
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ}
def am (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n
def hm (x : Fin n → ℝ) : ℝ :=
  if ∃ i, x i = 0 then 0 else (n : ℝ) / ∑ i, (x i)⁻¹
def pm (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  if p = 0 then (∏ i, x i) ^ (1 / (n : ℝ))
  else ((∑ i, (x i)^p) / n) ^ (1/p)
def valid (p : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∃ i j, x i ≠ x j) ∧
  (0 < p ∨ ∀ i, 0 < x i) ∧ pm p x ≠ hm x
def value (p : ℝ) (x : Fin n → ℝ) : ℝ := (am x - hm x)/(pm p x - hm x)
def values (n : ℕ) (p : ℝ) : Set ℝ := {z | ∃ x : Fin n → ℝ, valid p x ∧ value p x = z}
theorem neg_one_empty (n : ℕ) : values n (-1) = ∅ := by
  ext z
  simp only [values, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, ⟨_, _, h, hn⟩, _⟩
  have hp := h.resolve_left (by norm_num)
  have hne : ¬ ∃ i, x i = 0 := fun ⟨i,hi⟩ => (hp i).ne' hi
  apply hn
  simp [pm, hm, hne, Real.rpow_neg_one, inv_div]
theorem pm_one (x : Fin n → ℝ) : pm 1 x = am x := by simp [pm, am]
theorem one_value {x : Fin n → ℝ} (h : valid 1 x) : value 1 x = 1 := by
  have hn := h.2.2.2
  rw [pm_one] at hn
  rw [value, pm_one, div_self (sub_ne_zero.mpr hn)]
theorem zero_face_excluded {p : ℝ} (hp : p ≤ 0) {x : Fin n → ℝ}
    (hz : ∃ i, x i = 0) : ¬valid p x := by
  obtain ⟨i,hi⟩ := hz
  exact fun h => ((h.2.2.1.resolve_left (not_lt.mpr hp)) i).ne' hi
end Ratio132
