import Jensen132

/-! Attainable extrema for the original ratio, with no assumption on the denominator sign. -/
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {S T p : ℝ} {x y : Fin n → ℝ}

theorem layer_valid (hn : 0 < n) (hp : p ≠ -1) (hg : (n : ℝ)^2 < S*T)
    (hx : x ∈ layer n S T) : valid p x := by
  have hnex := layer_nonconstant hx hg
  have hs := layer_pm_side (p := p) hn hx hnex
  refine ⟨fun i ↦ (hx.1 i).le,hnex,Or.inr hx.1,?_⟩
  rcases lt_or_gt_of_ne hp with h | h
  · exact (hs.2 h).ne
  · exact (hs.1 h).ne'

theorem layer_value_iff (hn : 0 < n) (hT : 0 < T) (hg : (n : ℝ)^2 < S*T)
    (hx : x ∈ layer n S T) (hy : y ∈ layer n S T) (hp : p ≠ -1) :
    value p x ≤ value p y ↔ pm p y ≤ pm p x := by
  have hn' : 0 < (n : ℝ) := by positivity
  have ha : 0 < S/n - n/T := sub_pos.mpr ((div_lt_div_iff₀ hT hn').mpr (by nlinarith))
  obtain ⟨hax,hhx⟩ := layer_means hx
  obtain ⟨hay,hhy⟩ := layer_means hy
  have hsx := layer_pm_side (p := p) hn hx (layer_nonconstant hx hg)
  have hsy := layer_pm_side (p := p) hn hy (layer_nonconstant hy hg)
  rw [value, value, hax, hay, hhx, hhy]
  rw [hhx] at hsx
  rw [hhy] at hsy
  rcases lt_or_gt_of_ne hp with h | h
  · rw [← neg_le_neg_iff, ← div_neg, ← div_neg, neg_sub, neg_sub,
      div_le_div_iff_of_pos_left ha (sub_pos.mpr (hsy.2 h)) (sub_pos.mpr (hsx.2 h)),
      sub_le_sub_iff_left]
  · rw [div_le_div_iff_of_pos_left ha (sub_pos.mpr (hsx.1 h)) (sub_pos.mpr (hsy.1 h)),
      sub_le_sub_iff_right]

theorem layer_pm_two_ends (hn : 0 < n) (hp : p ≠ -1) (hp' : p ≠ 1)
    (hx : x ∈ layer n S T) (hne : ∃ i j, x i ≠ x j) :
    ∃ u ∈ layer n S T, ∃ v ∈ layer n S T,
      (∃ i j, u i < u j ∧ (∀ k, u k = u i ∨ u k = u j)) ∧
      (∃ i j, v i < v j ∧ (∀ k, v k = v i ∨ v k = v j)) ∧
      ∀ y ∈ layer n S T, pm p u ≤ pm p y ∧ pm p y ≤ pm p v := by
  obtain ⟨u,hu,v,hv,hmin,hmax,⟨_,_,heu⟩,⟨_,_,hev⟩⟩ := layer_extremal_pm hn hx hne p
  have hg := (strict_layer_gap hx hne).2
  exact ⟨u,hu,v,hv,multiplier_two_values hp hp' hu hg heu,
    multiplier_two_values hp hp' hv hg hev,fun _ hy ↦ ⟨hmin hy,hmax hy⟩⟩

theorem layer_value_two_ends (hn : 0 < n) (hp : p ≠ -1) (hp' : p ≠ 1)
    (hx : x ∈ layer n S T) (hne : ∃ i j, x i ≠ x j) :
    ∃ u ∈ layer n S T, ∃ v ∈ layer n S T, valid p u ∧ valid p v ∧
      (∃ i j, u i < u j ∧ (∀ k, u k = u i ∨ u k = u j)) ∧
      (∃ i j, v i < v j ∧ (∀ k, v k = v i ∨ v k = v j)) ∧
      ∀ y ∈ layer n S T, value p u ≤ value p y ∧ value p y ≤ value p v := by
  obtain ⟨hT,hg⟩ := strict_layer_gap hx hne
  obtain ⟨u,hu,v,hv,heu,hev,hh⟩ := layer_pm_two_ends hn hp hp' hx hne
  exact ⟨v,hv,u,hu,layer_valid hn hp hg hv,layer_valid hn hp hg hu,hev,heu,
    fun y hy ↦ ⟨(layer_value_iff hn hT hg hv hy hp).mpr (hh y hy).2,
      (layer_value_iff hn hT hg hy hu hp).mpr (hh y hy).1⟩⟩

end Ratio132
