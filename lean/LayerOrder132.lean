import Multiplier132

/-! Layer extrema control the original power mean, including the logarithmic branch. -/
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {S T p : ℝ} {x y : Fin n → ℝ}

theorem objective_le_iff_pm_le (hn : 0 < n) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    objective p x ≤ objective p y ↔ pm p x ≤ pm p y := by
  have hn' : 0 < (n : ℝ) := by positivity
  unfold objective pm
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    have hX : 0 < ∏ i, x i := prod_pos fun i _ ↦ hx i
    have hY : 0 < ∏ i, y i := prod_pos fun i _ ↦ hy i
    rw [Real.rpow_le_rpow_iff hX.le hY.le (one_div_pos.mpr hn'),
      ← Real.log_le_log_iff hX hY, Real.log_prod (fun i _ ↦ (hx i).ne'),
      Real.log_prod (fun i _ ↦ (hy i).ne')]
  · simp only [if_neg hp, div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, mem_univ _⟩
    have hX : 0 < (∑ i, x i ^ p) / (n : ℝ) :=
      div_pos (sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) _) hu) hn'
    have hY : 0 < (∑ i, y i ^ p) / (n : ℝ) :=
      div_pos (sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hy i) _) hu) hn'
    rcases lt_or_gt_of_ne hp with h | h
    · rw [Real.rpow_le_rpow_iff_of_neg hX hY (one_div_neg.mpr h),
        div_le_div_iff_of_pos_right hn', ← neg_le_neg_iff, ← div_neg, ← div_neg,
        div_le_div_iff_of_pos_right (neg_pos.mpr h)]
    · rw [Real.rpow_le_rpow_iff hX.le hY.le (one_div_pos.mpr h),
        div_le_div_iff_of_pos_right hn', div_le_div_iff_of_pos_right h]

theorem layer_extremal_pm (hn : 0 < n) (hx : x ∈ layer n S T)
    (hne : ∃ i j, x i ≠ x j) (p : ℝ) :
    ∃ u ∈ layer n S T, ∃ v ∈ layer n S T,
      IsMinOn (pm p) (layer n S T) u ∧ IsMaxOn (pm p) (layer n S T) v ∧
      (∃ l m : ℝ, ∀ i, u i ^ (p-1) = l - m*(u i ^ 2)⁻¹) ∧
      (∃ l m : ℝ, ∀ i, v i ^ (p-1) = l - m*(v i ^ 2)⁻¹) := by
  obtain ⟨hT,hgap⟩ := strict_layer_gap hx hne
  obtain ⟨⟨u, hu, hlo⟩, v, hv, hhi⟩ := layer_extrema p hT hx
  refine ⟨u, hu, v, hv, ?_, ?_, layer_multiplier hu hgap (Or.inl hlo),
    layer_multiplier hv hgap (Or.inr hhi)⟩
  · exact isMinOn_iff.mpr fun _ hw ↦ (objective_le_iff_pm_le hn hu.1 hw.1).mp (hlo hw)
  · exact isMaxOn_iff.mpr fun _ hw ↦ (objective_le_iff_pm_le hn hw.1 hv.1).mp (hhi hw)

end Ratio132
