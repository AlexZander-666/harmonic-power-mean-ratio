import Hessian132

/-! The singleton group at each constrained extremum, for every nonexceptional order. -/
noncomputable section
namespace Ratio132
variable {n : ℕ} {S T p : ℝ} {x : Fin n → ℝ}

theorem layer_extrema_multiplicity (hp : p ≠ -1) (hp' : p ≠ 1)
    (hx : x ∈ layer n S T) (hg : (n : ℝ)^2 < S*T)
    (he : IsExtrOn (objective p) (layer n S T) x) :
    ∃ i j, x i < x j ∧ (∀ k, x k = x i ∨ x k = x j) ∧
      ((p < -1 ∨ 1 < p) →
        (IsMinOn (objective p) (layer n S T) x → ∀ k, x k = x i → k = i) ∧
        (IsMaxOn (objective p) (layer n S T) x → ∀ k, x k = x j → k = j)) ∧
      ((-1 < p ∧ p < 1) →
        (IsMinOn (objective p) (layer n S T) x → ∀ k, x k = x j → k = j) ∧
        (IsMaxOn (objective p) (layer n S T) x → ∀ k, x k = x i → k = i)) := by
  obtain ⟨l,m,hm⟩ := layer_multiplier hx hg he
  obtain ⟨i,j,hij,hk⟩ := multiplier_two_values hp hp' hx hg hm
  have hb := curve_bracket hp hp' (sq_pos_of_pos (hx.1 i))
    ((sq_lt_sq₀ (hx.1 i).le (hx.1 j).le).mpr hij)
    (curve_equation (hx.1 i) (hm i)) (curve_equation (hx.1 j) (hm j))
  have hlo (q : Fin n) (hq : curveSlope p (x q ^ 2) < l)
      (hmin : IsMinOn (objective p) (layer n S T) x) (k : Fin n) (heq : x k = x q) :
      k = q := by
    by_contra hne
    exact (not_le.mpr hq) ((repeated_second hx hg hm (Ne.symm hne) heq.symm).1 hmin)
  have hhi (q : Fin n) (hq : l < curveSlope p (x q ^ 2))
      (hmax : IsMaxOn (objective p) (layer n S T) x) (k : Fin n) (heq : x k = x q) :
      k = q := by
    by_contra hne
    exact (not_le.mpr hq) ((repeated_second hx hg hm (Ne.symm hne) heq.symm).2 hmax)
  refine ⟨i,j,hij,hk,?_,?_⟩
  · intro h
    rcases hb with ⟨_,hi,hj⟩ | ⟨h',_,_⟩
    · exact ⟨hlo i hi, hhi j hj⟩
    · rcases h with h | h <;> linarith
  · intro h
    rcases hb with ⟨h',_,_⟩ | ⟨_,hj,hi⟩
    · rcases h' with h' | h' <;> linarith
    · exact ⟨hlo j hj, hhi i hi⟩

end Ratio132
