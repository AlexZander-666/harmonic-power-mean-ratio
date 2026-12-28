import FaceDecay132

/-! Continuity on nonzero positive-order faces and the signed infinite limits. -/
noncomputable section
namespace Ratio132
open Filter Finset
open scoped Topology
variable {n : ℕ} {S p : ℝ} {x : Fin n → ℝ}
variable {α : Type*} {L : Filter α} {X : α → Fin n → ℝ}

theorem hm_nonneg_coord_bound (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ hm x ∧ hm x ≤ n * x i := by
  by_cases hz : ∃ j, x j = 0
  · rw [hm,if_pos hz]
    exact ⟨le_rfl,mul_nonneg (by positivity) (hx i)⟩
  have hp (j : Fin n) : 0 < x j := (hx j).lt_of_ne (Ne.symm (fun h ↦ hz ⟨j,h⟩))
  obtain ⟨he,ht⟩ := hm_eq_pos_coords hn hp
  have hlow := (layer_bounds (layer_self hp) i).1
  rw [he,div_eq_mul_inv]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left hlow (by positivity)⟩

theorem hm_tendsto_zero_coord (hn : 0 < n) (hx : ∀ᶠ t in L, ∀ i, 0 ≤ X t i)
    (i : Fin n) (hi : Tendsto (fun t ↦ X t i) L (𝓝 0)) :
    Tendsto (fun t ↦ hm (X t)) L (𝓝 0) := by
  have h := hx.mono fun _ hy ↦ hm_nonneg_coord_bound hn hy i
  exact squeeze_zero' (h.mono fun _ hy ↦ hy.1) (h.mono fun _ hy ↦ hy.2)
    (by simpa using hi.const_mul (n : ℝ))

theorem face_valid_pos (hn : 0 < n) (hp : 0 < p)
    (hx : ∀ i, 0 ≤ x i) (hz : ∃ i, x i = 0) (hpos : ∃ j, 0 < x j) :
    valid p x := by
  obtain ⟨j,hj⟩ := hpos
  have hsum : 0 < ∑ i, x i ^ p :=
    sum_pos' (fun i _ ↦ Real.rpow_nonneg (hx i) p)
      ⟨j,mem_univ _,Real.rpow_pos_of_pos hj _⟩
  obtain ⟨i,hi⟩ := hz
  refine ⟨hx, ⟨i,j,hi ▸ ?_⟩, Or.inl hp, ?_⟩
  · exact hi ▸ hj.ne
  · rw [pm,if_neg hp.ne',hm,if_pos (show ∃ k, x k = 0 from ⟨i,hi⟩)]
    exact (Real.rpow_pos_of_pos (div_pos hsum (by positivity)) _).ne'

theorem value_tendsto_pos_face (hn : 0 < n) (hp : 0 < p)
    (hx : ∀ i, 0 ≤ x i) (hz : ∃ i, x i = 0) (hpos : ∃ j, 0 < x j)
    (hX : ∀ᶠ t in L, ∀ i, 0 ≤ X t i) (ht : Tendsto X L (𝓝 x)) :
    Tendsto (fun t ↦ value p (X t)) L (𝓝 (value p x)) := by
  have hxy := tendsto_pi_nhds.mp ht
  have ha : Tendsto (fun t ↦ am (X t)) L (𝓝 (am x)) :=
    (tendsto_finsetSum (f := fun i t ↦ X t i) (a := x) univ fun i _ ↦ hxy i).div_const _
  have hm0 : Tendsto (fun t ↦ hm (X t)) L (𝓝 (hm x)) := by
    rw [show hm x = 0 from if_pos hz]
    obtain ⟨i,hi⟩ := hz
    exact hm_tendsto_zero_coord hn hX i (hi ▸ hxy i)
  have hpm : Tendsto (fun t ↦ pm p (X t)) L (𝓝 (pm p x)) := by
    simp only [pm, if_neg hp.ne']
    exact ((tendsto_finsetSum (f := fun i t ↦ X t i ^ p) (a := fun i ↦ x i ^ p)
      univ fun i _ ↦ (hxy i).rpow_const (Or.inr hp.le)).div_const _).rpow_const
        (Or.inr (one_div_pos.mpr hp).le)
  exact (ha.sub hm0).div (hpm.sub hm0) (sub_ne_zero.mpr (face_valid_pos hn hp hx hz hpos).2.2.2)

theorem value_continuousWithinAt_pos_face (hn : 0 < n) (hp : 0 < p)
    (hx : ∀ i, 0 ≤ x i) (hz : ∃ i, x i = 0) (hpos : ∃ j, 0 < x j) :
    ContinuousWithinAt (value p) {y : Fin n → ℝ | ∀ i, 0 ≤ y i} x :=
  value_tendsto_pos_face (X := id) hn hp hx hz hpos eventually_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem value_nonpos_diverges (hn : 0 < n) (hS : 0 < S) (hp : p ≤ 0)
    (hx : ∀ᶠ t in L, ∀ i, 0 < X t i) (hs : ∀ᶠ t in L, ∑ i, X t i = S)
    (he : ∀ᶠ t in L, ∃ i j, X t i ≠ X t j)
    (hh : Tendsto (fun t ↦ hm (X t)) L (𝓝 0)) :
    (p < -1 → Tendsto (fun t ↦ value p (X t)) L atBot) ∧
    (-1 < p → Tendsto (fun t ↦ value p (X t)) L atTop) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have ha : Tendsto (fun t ↦ am (X t)) L (𝓝 (S/n)) :=
    (show Tendsto (fun t ↦ ∑ i, X t i) L (𝓝 S) from
      tendsto_const_nhds.congr' (hs.mono fun _ ht ↦ ht.symm)).div_const _
  have ha' : Tendsto (fun t ↦ am (X t) - hm (X t)) L (𝓝 (S/n)) := by
    simpa using ha.sub hh
  have hd : Tendsto (fun t ↦ pm p (X t) - hm (X t)) L (𝓝 0) := by
    simpa using (pm_tendsto_zero_nonpos hn hp hx hs hh).sub hh
  have hside := (hx.and he).mono fun _ ht ↦ layer_pm_side (p := p) hn (layer_self ht.1) ht.2
  constructor
  · intro hp'
    have ht : Tendsto (fun t ↦ pm p (X t) - hm (X t)) L (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd,hside.mono fun _ ht ↦ sub_neg.mpr (ht.2 hp')⟩
    simpa only [value,div_eq_mul_inv,Pi.inv_apply] using
      ha'.pos_mul_atBot (div_pos hS hn') ht.inv_tendsto_nhdsLT_zero
  · intro hp'
    have ht : Tendsto (fun t ↦ pm p (X t) - hm (X t)) L (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd,hside.mono fun _ ht ↦ sub_pos.mpr (ht.1 hp')⟩
    simpa only [value,div_eq_mul_inv,Pi.inv_apply] using
      ha'.pos_mul_atTop (div_pos hS hn') ht.inv_tendsto_nhdsGT_zero

end Ratio132
