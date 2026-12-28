import SharpLift132
noncomputable section
namespace Ratio132
variable {n k : ℕ} {a p : ℝ}

theorem sharp_edge_low (hk : 0 < k) (hkn : k < n) (ha : a = (k:ℝ)/n) (hp : 0 < p)
    (hm : MaxCount n p k) (hw : ∀ t > 1, W a p t < 1)
    (hwit : ∀ x : Fin n → ℝ, form k 0 1 x → valid p x ∧ value p x = edge a p)
    (face : ∀ x : Fin n → ℝ, valid p x → (∃ i, x i = 0) →
       edge a p ≤ value p x ∧ (value p x = edge a p ↔ form k 0 1 x)) :
    lower n p (edge a p) (form k 0 1) := by
  subst a
  obtain ⟨ha,hb⟩ := two_fraction hk hkn
  have hne : p ≠ -1 := by linarith
  have hs := edge_min ha hb hp (regular_of_count hk hkn hne) hw
  have aux (x : Fin n → ℝ) (hx : valid p x) :
      edge ((k:ℝ)/n) p ≤ value p x ∧
      (value p x = edge ((k:ℝ)/n) p → form k 0 1 x) := by
    rcases valid_cases hx with hx'|⟨_,hz⟩
    · obtain ⟨t,ht,hlow,_⟩ := lift_low hk hkn hne hm hx' hx.2.1
      have hlt := (hs t ht).trans_le hlow
      exact ⟨hlt.le, fun e => (hlt.ne' e).elim⟩
    exact ⟨(face x hx hz).1,(face x hx hz).2.mp⟩
  obtain ⟨y,hy,_⟩ := exists_zero_edge hk hkn hp
  refine ⟨⟨⟨y,hwit y hy⟩, ?_⟩,fun x hx => ⟨(aux x hx).2,fun hf => (hwit x hf).2⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (aux x hx).1

theorem sharp_edge_high (hk : 0 < k) (hkn : k < n) (ha : a = (k:ℝ)/n) (hp : 0 < p)
    (hm : MinCount n p k) (hw : ∀ t > 1, 1 < W a p t)
    (hwit : ∀ x : Fin n → ℝ, form k 0 1 x → valid p x ∧ value p x = edge a p)
    (face : ∀ x : Fin n → ℝ, valid p x → (∃ i, x i = 0) →
       value p x ≤ edge a p ∧ (value p x = edge a p ↔ form k 0 1 x)) :
    upper n p (edge a p) (form k 0 1) := by
  subst a
  obtain ⟨ha,hb⟩ := two_fraction hk hkn
  have hne : p ≠ -1 := by linarith
  have hs := edge_max ha hb hp (regular_of_count hk hkn hne) hw
  have aux (x : Fin n → ℝ) (hx : valid p x) :
      value p x ≤ edge ((k:ℝ)/n) p ∧
      (value p x = edge ((k:ℝ)/n) p → form k 0 1 x) := by
    rcases valid_cases hx with hx'|⟨_,hz⟩
    · obtain ⟨t,ht,hlow,_⟩ := lift_high hk hkn hne hm hx' hx.2.1
      have hlt := hlow.trans_lt (hs t ht)
      exact ⟨hlt.le, fun e => (hlt.ne e).elim⟩
    exact ⟨(face x hx hz).1,(face x hx hz).2.mp⟩
  obtain ⟨y,hy,_⟩ := exists_zero_edge hk hkn hp
  refine ⟨⟨⟨y,hwit y hy⟩, ?_⟩,fun x hx => ⟨(aux x hx).2,fun hf => (hwit x hf).2⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (aux x hx).1
end Ratio132
