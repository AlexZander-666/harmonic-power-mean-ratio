import WRoots132

/-! Existence and uniqueness as separate propositions, and finite brackets. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {a p : ℝ}

private theorem side_excludes (ha : 0 < a) (hb : a < 1)
    (hs : (∀ t > 1, W a p t < 1) ∨ (∀ t > 1, 1 < W a p t)) :
    ¬ ∃ t, root a p t := by
  rintro ⟨t, ht⟩
  have he := (root_iff_W ha hb ht.1).mp ht
  exact hs.elim (fun h => (h t ht.1).ne he) (fun h => (h t ht.1).ne' he)

theorem small_root_iff (ha : 0 < a) (hc : a ≤ 1/3) (h : p^2-1 ≠ 0) :
    (∃ t, root a p t) ↔ gamma a < p := by
  constructor
  · intro hr
    by_contra! hp
    have hb : a < 1 := by linarith
    apply side_excludes ha hb _ hr
    by_cases hv : p < -1 ∨ 1 < p
    · exact Or.inl (W_small_below ha hc hv hp)
    · push Not at hv
      exact Or.inr (W_small_above ha hc
        (hv.1.lt_of_ne (by intro he; rw [← he] at h; norm_num at h))
        (hv.2.lt_of_ne (by intro he; rw [he] at h; norm_num at h)))
  · intro hp
    obtain ⟨t, ht, _⟩ := W_small_up ha hc hp
    exact ⟨t, ht.1⟩

theorem large_root_iff (hd : 2/3 ≤ a) (hb : a < 1) (h : p^2-1 ≠ 0) :
    (∃ t, root a p t) ↔ p < gamma a := by
  constructor
  · intro hr
    by_contra! hp
    exact side_excludes (by linarith : 0 < a) hb (Or.inr (W_large_above hd hb hp)) hr
  · intro hp
    by_cases hv : p < -1 ∨ 1 < p
    · obtain ⟨t, ht, _⟩ := W_large_down hd hb hv hp
      exact ⟨t, ht.1⟩
    · push Not at hv
      obtain ⟨t, ht, _⟩ := W_large_up hd hb
        (hv.1.lt_of_ne (by intro he; rw [← he] at h; norm_num at h))
        (hv.2.lt_of_ne (by intro he; rw [he] at h; norm_num at h))
      exact ⟨t, ht.1⟩

private theorem dyadic_bracket {t : ℝ} (ht : 1 < t) :
    ∀ᶠ j : ℕ in atTop, 1 < 1+(1/2:ℝ)^j ∧ 1+(1/2:ℝ)^j < t ∧ t < (2:ℝ)^j := by
  have lo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hi := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [lo.eventually (eventually_lt_nhds (sub_pos.mpr ht)),
    hi.eventually (eventually_gt_atTop t)] with j hj hj'
  exact ⟨lt_add_of_pos_right _ (by positivity), by linarith, hj'⟩

theorem WUp.bracket (h : WUp a p) :
    ∀ᶠ j : ℕ in atTop, W a p (1+(1/2:ℝ)^j) < 1 ∧ 1 < W a p ((2:ℝ)^j) := by
  obtain ⟨t, ht, hl, hr, _⟩ := h
  filter_upwards [dyadic_bracket ht.1.1] with j hj
  exact ⟨hl _ hj.1 hj.2.1, hr _ hj.2.2⟩

theorem WDown.bracket (h : WDown a p) :
    ∀ᶠ j : ℕ in atTop, 1 < W a p (1+(1/2:ℝ)^j) ∧ W a p ((2:ℝ)^j) < 1 := by
  obtain ⟨t, ht, hl, hr, _⟩ := h
  filter_upwards [dyadic_bracket ht.1.1] with j hj
  exact ⟨hl _ hj.1 hj.2.1, hr _ hj.2.2⟩

theorem W_profile_cases {n : ℕ} (hn : 3 ≤ n) (p : ℝ) :
    let c := 1 / (n:ℝ)
    let d := 1-c
    (p < -1 → (∀ t > 1, W c p t < 1) ∧ WDown d p) ∧
    (-1 < p → p < 1 → (∀ t > 1, 1 < W c p t) ∧ WUp d p) ∧
    (1 < p → p < gamma d → (∀ t > 1, W c p t < 1) ∧ WDown d p) ∧
    (gamma d ≤ p → p ≤ gamma c → (∀ t > 1, W c p t < 1) ∧ (∀ t > 1, 1 < W d p t)) ∧
    (gamma c < p → WUp c p ∧ (∀ t > 1, 1 < W d p t)) := by
  intro c d
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < c := one_div_pos.mpr (by linarith)
  have hc : c ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hn'
  have hd : 2/3 ≤ d := by unfold d; linarith
  have hb : d < 1 := by unfold d; linarith
  have h1 := gamma_gt_one (by linarith : 0 < d) hb
  have h2 := large_gamma hd hb
  have h3 := small_gamma ha hc
  exact ⟨fun hp => ⟨W_small_below ha hc (Or.inl hp) (by linarith),
      W_large_down hd hb (Or.inl hp) (by linarith)⟩,
    fun hp hp' => ⟨W_small_above ha hc hp hp', W_large_up hd hb hp hp'⟩,
    fun hp hp' => ⟨W_small_below ha hc (Or.inr hp) (by linarith),
      W_large_down hd hb (Or.inr hp) hp'⟩,
    fun hp hp' => ⟨W_small_below ha hc (Or.inr (h1.trans_le hp)) hp', W_large_above hd hb hp⟩,
    fun hp => ⟨W_small_up ha hc hp, W_large_above hd hb (by linarith)⟩⟩

end Ratio132
