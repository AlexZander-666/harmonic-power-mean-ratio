import Domain132

/-! Positive layers at prescribed sum and reciprocal sum. -/
noncomputable section
namespace Ratio132
open Finset

variable {n : ℕ} {S T : ℝ} {x : Fin n → ℝ}

def layer (n : ℕ) (S T : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = S ∧ ∑ i, (x i)⁻¹ = T}

def objective (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if p = 0 then Real.log (x i) else (x i)^p / p

theorem layer_self (hx : ∀ i, 0 < x i) :
    x ∈ layer n (∑ i, x i) (∑ i, (x i)⁻¹) := ⟨hx, rfl, rfl⟩

theorem layer_bounds (hx : x ∈ layer n S T) (i : Fin n) : T⁻¹ ≤ x i ∧ x i ≤ S := by
  have hi : (x i)⁻¹ ≤ T := by
    rw [← hx.2.2]
    exact single_le_sum (f := fun j ↦ (x j)⁻¹) (fun j _ ↦ (inv_pos.mpr (hx.1 j)).le)
      (mem_univ i)
  constructor
  · simpa only [inv_inv] using
      (inv_le_inv₀ ((inv_pos.mpr (hx.1 i)).trans_le hi) (inv_pos.mpr (hx.1 i))).mpr hi
  · rw [← hx.2.1]
    exact single_le_sum (f := x) (fun j _ ↦ (hx.1 j).le) (mem_univ i)

theorem layer_compact (n : ℕ) (S : ℝ) (hT : 0 < T) : IsCompact (layer n S T) := by
  let box := Set.Icc (fun _ : Fin n ↦ T⁻¹) (fun _ : Fin n ↦ S)
  let f (y : Fin n → ℝ) := (∑ i, y i, ∑ i, (y i)⁻¹)
  have pos : ∀ y ∈ box, ∀ i, 0 < y i :=
    fun _ hy i ↦ (inv_pos.mpr hT).trans_le (hy.1 i)
  have sub : layer n S T ⊆ box :=
    fun _ hy ↦ ⟨fun i ↦ (layer_bounds hy i).1, fun i ↦ (layer_bounds hy i).2⟩
  have cf : ContinuousOn f box := by
    apply ContinuousOn.prodMk
    · exact continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn
    · exact continuousOn_finsetSum _ fun i _ ↦
        (continuous_apply i).continuousOn.inv₀ fun y hy ↦ (pos y hy i).ne'
  have eq : layer n S T = box ∩ f ⁻¹' {(S, T)} := by
    ext y
    constructor
    · exact fun hy ↦ ⟨sub hy, Prod.ext hy.2.1 hy.2.2⟩
    · rintro ⟨hy, h⟩
      change f y = (S, T) at h
      exact ⟨pos y hy, congrArg Prod.fst h, congrArg Prod.snd h⟩
  exact (show IsCompact box from isCompact_Icc).of_isClosed_subset
    (eq.symm ▸ cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) sub

theorem objective_continuousOn_layer (n : ℕ) (S T p : ℝ) :
    ContinuousOn (objective p) (layer n S T) := by
  unfold objective
  apply continuousOn_finsetSum
  intro i _
  by_cases hp : p = 0
  · simp only [if_pos hp]
    exact (continuous_apply i).continuousOn.log fun _ hy ↦ (hy.1 i).ne'
  · simp only [if_neg hp]
    exact ((continuous_apply i).continuousOn.rpow_const fun _ hy ↦
      Or.inl (hy.1 i).ne').div_const p

theorem layer_extrema (p : ℝ) (hT : 0 < T) (hx : x ∈ layer n S T) :
    (∃ y ∈ layer n S T, IsMinOn (objective p) (layer n S T) y) ∧
    (∃ y ∈ layer n S T, IsMaxOn (objective p) (layer n S T) y) := by
  have hc := layer_compact n S hT
  have hf := objective_continuousOn_layer n S T p
  exact ⟨hc.exists_isMinOn ⟨x,hx⟩ hf, hc.exists_isMaxOn ⟨x,hx⟩ hf⟩

theorem layer_means (hx : x ∈ layer n S T) : am x = S/n ∧ hm x = n/T := by
  have hn : ¬∃ i, x i = 0 := fun ⟨i,hi⟩ ↦ (hx.1 i).ne' hi
  simp [am, hm, hn, hx.2.1, hx.2.2]

end Ratio132
