import Lift132
noncomputable section
namespace Ratio132
open Filter Topology Set
variable {n k : ℕ} {a p r : ℝ} {x : Fin n → ℝ}

theorem valid_cases (hx : valid p x) :
    (∀ i, 0 < x i) ∨ (0 < p ∧ ∃ i, x i = 0) := by
  by_cases hz : ∃ i, x i = 0
  · exact Or.inr ⟨hx.2.2.1.resolve_right (fun h => hz.elim fun i hi => (h i).ne' hi),hz⟩
  exact Or.inl (fun i => lt_of_le_of_ne (hx.1 i) (fun e => hz ⟨i,e.symm⟩))

theorem inner_low (hk : 0 < k) (hkn : k < n) (ha : a = (k:ℝ)/n) (hp : p ≠ -1)
    (hm : MaxCount n p k) (hw : WUp a p)
    (face : ∀ x : Fin n → ℝ, valid p x → 0 < p → (∃ i, x i = 0) → edge a p ≤ value p x) :
    ∃ t, onlyRoot a p t ∧ lower n p (inside a p t) (form k 1 t) := by
  subst a
  obtain ⟨r,hr,hl,hu,_⟩ := hw
  obtain ⟨ha,hb⟩ := two_fraction hk hkn
  have hreg := regular_of_count hk hkn hp
  have he := root_value ha hb hreg hr.1
  have hh {t : ℝ} := profile_min (t:=t) ha hb hreg hr.1 hl hu
  have aux (x : Fin n → ℝ) (hx : valid p x) :
      inside ((k:ℝ)/n) p r ≤ value p x ∧
      (value p x = inside ((k:ℝ)/n) p r → form k 1 r x) := by
    rcases valid_cases hx with hx'|⟨hpp,hz⟩
    · obtain ⟨t,ht,hlow,heq⟩ := lift_low hk hkn hp hm hx' hx.2.1
      rcases eq_or_ne t r with htr|htr
      · subst t
        rw [he] at hlow heq
        exact ⟨hlow, fun e => heq e.symm⟩
      have hs := (hh ht htr).trans_le hlow
      exact ⟨hs.le,fun e => (hs.ne' e).elim⟩
    have hrr : r < r+1 := by linarith
    have hr1 := hr.1.1.trans hrr
    have hm' : StrictMonoOn (ratio ((k:ℝ)/n) p) (Ioi r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi r)
      · exact fun _ h => (turning ha hb hreg (hr.1.1.trans h)).1.continuousWithinAt
      rw [interior_Ioi]
      exact fun x h => (turning ha hb hreg (hr.1.1.trans h)).2.2 (hu x h)
    have hbnd : ratio ((k:ℝ)/n) p (r+1) ≤ edge ((k:ℝ)/n) p := by
      apply ge_of_tendsto (edge_limit ha hb hpp)
      filter_upwards [eventually_gt_atTop (r+1)] with s hs
      exact (hm' hrr (hrr.trans hs) hs).le
    have hs := (hh hr1 hrr.ne').trans_le (hbnd.trans (face x hx hpp hz))
    exact ⟨hs.le,fun e => (hs.ne' e).elim⟩
  refine ⟨r,hr,⟨he ▸ two_ratio_mem hk hkn hr.1.1 (hreg r hr.1.1), ?_⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (aux x hx).1
  · exact fun x hx => ⟨(aux x hx).2, fun hf => (form_two_value hk hkn hr.1.1 hf hx).trans he⟩

theorem inner_high (hk : 0 < k) (hkn : k < n) (ha : a = (k:ℝ)/n) (hp : p ≠ -1)
    (hm : MinCount n p k) (hw : WDown a p)
    (face : ∀ x : Fin n → ℝ, valid p x → 0 < p → (∃ i, x i = 0) → value p x ≤ edge a p) :
    ∃ t, onlyRoot a p t ∧ upper n p (inside a p t) (form k 1 t) := by
  subst a
  obtain ⟨r,hr,hl,hu,_⟩ := hw
  obtain ⟨ha,hb⟩ := two_fraction hk hkn
  have hreg := regular_of_count hk hkn hp
  have he := root_value ha hb hreg hr.1
  have hh {t : ℝ} := profile_max (t:=t) ha hb hreg hr.1 hl hu
  have aux (x : Fin n → ℝ) (hx : valid p x) :
      value p x ≤ inside ((k:ℝ)/n) p r ∧
      (value p x = inside ((k:ℝ)/n) p r → form k 1 r x) := by
    rcases valid_cases hx with hx'|⟨hpp,hz⟩
    · obtain ⟨t,ht,hlow,heq⟩ := lift_high hk hkn hp hm hx' hx.2.1
      rcases eq_or_ne t r with htr|htr
      · subst t
        rw [he] at hlow heq
        exact ⟨hlow, fun e => heq e.symm⟩
      have hs := hlow.trans_lt (hh ht htr)
      exact ⟨hs.le,fun e => (hs.ne e).elim⟩
    have hrr : r < r+1 := by linarith
    have hr1 := hr.1.1.trans hrr
    have hm' : StrictAntiOn (ratio ((k:ℝ)/n) p) (Ioi r) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi r)
      · exact fun _ h => (turning ha hb hreg (hr.1.1.trans h)).1.continuousWithinAt
      rw [interior_Ioi]
      exact fun x h => (turning ha hb hreg (hr.1.1.trans h)).2.1 (hu x h)
    have hbnd : edge ((k:ℝ)/n) p ≤ ratio ((k:ℝ)/n) p (r+1) := by
      apply le_of_tendsto (edge_limit ha hb hpp)
      filter_upwards [eventually_gt_atTop (r+1)] with s hs
      exact (hm' hrr (hrr.trans hs) hs).le
    have hs := ((face x hx hpp hz).trans hbnd).trans_lt (hh hr1 hrr.ne')
    exact ⟨hs.le,fun e => (hs.ne e).elim⟩
  refine ⟨r,hr,⟨he ▸ two_ratio_mem hk hkn hr.1.1 (hreg r hr.1.1), ?_⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (aux x hx).1
  · exact fun x hx => ⟨(aux x hx).2, fun hf => (form_two_value hk hkn hr.1.1 hf hx).trans he⟩
end Ratio132
