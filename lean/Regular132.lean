import Layer132

/-! Strict layer gap and constraint regularity. -/
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {S T : ℝ} {x : Fin n → ℝ}

theorem strict_layer_gap (hx : x ∈ layer n S T) (hne : ∃ i j, x i ≠ x j) :
    0 < T ∧ (n : ℝ)^2 < S*T := by
  obtain ⟨i, j, hij⟩ := hne
  have hT : 0 < T := by
    rw [← hx.2.2]
    exact sum_pos' (fun k _ ↦ (inv_pos.mpr (hx.1 k)).le)
      ⟨i, mem_univ _, inv_pos.mpr (hx.1 i)⟩
  refine ⟨hT, ?_⟩
  let m := (n : ℝ)/T
  have hn : ∃ k, x k ≠ m := by
    by_cases hi : x i = m
    · exact ⟨j, fun hj ↦ hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨k,hk⟩ := hn
  have hp : 0 < ∑ l, (x l-m)^2 / x l :=
    sum_pos' (fun l _ ↦ div_nonneg (sq_nonneg _) (hx.1 l).le)
      ⟨k, mem_univ k, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)) (hx.1 k)⟩
  have eq : (∑ l, (x l-m)^2 / x l) = S - n*(2*m) + m^2*T := by
    calc
      _ = ∑ l, (x l - 2*m + m^2*(x l)⁻¹) := by
        apply sum_congr rfl
        intro l _
        have hl := (hx.1 l).ne'
        field_simp
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (m^2), hx.2.1, hx.2.2]
        simp
  rw [eq] at hp
  dsimp [m] at hp
  field_simp at hp
  linarith

theorem layer_nonconstant (hx : x ∈ layer n S T) (hgap : (n : ℝ)^2 < S*T) :
    ∃ i j, x i ≠ x j := by
  by_cases h : Nonempty (Fin n)
  · obtain ⟨i⟩ := h
    by_contra! he
    have hc : x = fun _ ↦ x i := funext (fun j ↦ he j i)
    have hs := hx.2.1
    have ht := hx.2.2
    rw [hc] at hs ht
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs ht
    rw [← hs, ← ht] at hgap
    have hi := (hx.1 i).ne'
    field_simp at hgap
    linarith
  · have nh : n = 0 := by
      by_contra hn
      exact h ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    subst n
    have hs := hx.2.1
    simp at hs
    simp [← hs] at hgap

theorem layer_regular (hx : x ∈ layer n S T) (hgap : (n : ℝ)^2 < S*T)
    {a b : ℝ} (h : ∀ i, a - b*(x i ^ 2)⁻¹ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨i,j,hij⟩ := layer_nonconstant hx hgap
  have hd : (x i ^ 2)⁻¹ ≠ (x j ^ 2)⁻¹ :=
    fun he ↦ hij ((sq_eq_sq₀ (hx.1 i).le (hx.1 j).le).mp (inv_injective he))
  have hb : b = 0 := by
    have hb' : b*((x i ^ 2)⁻¹ - (x j ^ 2)⁻¹) = 0 := by linarith [h i,h j]
    exact (mul_eq_zero.mp hb').resolve_right (sub_ne_zero.mpr hd)
  exact ⟨by simpa [hb] using h i, hb⟩

end Ratio132
