import Classification132
import Multiplicity132
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {p : ℝ} {x : Fin n → ℝ} {i j : Fin n}

theorem one_big (hx : 0 < x i) (hij : x i < x j)
    (hall : ∀ k, x k = x i ∨ x k = x j) (h : ∀ k, x k = x j → k = j) :
    ∃ t > 1, form 1 1 t x := by
  refine ⟨x j/x i, (one_lt_div hx).mpr hij, {j}, card_singleton _, x i, hx, ?_⟩
  intro k
  by_cases hk : k = j
  · subst k
    simp [mul_div_cancel₀ _ hx.ne']
  · simpa [hk] using (hall k).resolve_right (fun e => hk (h k e))

theorem one_small (hx : 0 < x i) (hij : x i < x j)
    (hall : ∀ k, x k = x i ∨ x k = x j) (h : ∀ k, x k = x i → k = i) :
    ∃ t > 1, form (n-1) 1 t x := by
  refine ⟨x j/x i, (one_lt_div hx).mpr hij, univ.erase i, by simp, x i, hx, ?_⟩
  intro k
  by_cases hk : k = i
  · subst k
    simp
  · simpa [hk, mul_div_cancel₀ _ hx.ne'] using (hall k).resolve_left (fun e => hk (h k e))

theorem counts (n : ℕ) (p : ℝ) : Counts n p := by
  constructor
  · intro H
    have h : p ≠ -1 := by rcases H with H|H <;> linarith
    have h' : p ≠ 1 := by rcases H with H|H <;> linarith
    constructor
    · intro S T x hx hg he
      obtain ⟨i,j,hij,ha,hb,_⟩ := layer_extrema_multiplicity h h' hx hg (Or.inr he)
      exact one_big (hx.1 i) hij ha ((hb H).2 he)
    · intro S T x hx hg he
      obtain ⟨i,j,hij,ha,hb,_⟩ := layer_extrema_multiplicity h h' hx hg (Or.inl he)
      exact one_small (hx.1 i) hij ha ((hb H).1 he)
  · intro H
    constructor
    · intro S T x hx hg he
      obtain ⟨i,j,hij,ha,_,hb⟩ := layer_extrema_multiplicity H.1.ne' H.2.ne hx hg (Or.inr he)
      exact one_small (hx.1 i) hij ha ((hb H).2 he)
    · intro S T x hx hg he
      obtain ⟨i,j,hij,ha,_,hb⟩ := layer_extrema_multiplicity H.1.ne' H.2.ne hx hg (Or.inl he)
      exact one_big (hx.1 i) hij ha ((hb H).1 he)

/-- Sharp bounds, root uniqueness, attainment and all equality cases for the original domain. -/
theorem sharp_all : Full132 := fun n hn p => classification hn p (counts n p)
end Ratio132
