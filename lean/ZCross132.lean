import ZShape132

/-! Strict crossing statements on the open half-line. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {r q : ℝ}

private theorem zlog_below_after (h : r^2-1 ≠ 0) (hr : r < 2) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) (hn : zlog r x < 0) : zlog r y < zlog r x := by
  rcases lt_or_ge 0 r with hp | hn'
  · exact below_after (zlog_concave h hp (by linarith)) (zlog_zero r) hx hxy hn
  · exact zlog_strictAnti h hn' hx (hx.trans hxy) hxy

/-- Every level strictly between zero and one is crossed downwards exactly once. -/
theorem Z_down_cross (h : r^2-1 ≠ 0) (hr : r < 2) (hq : 0 < q) (hq' : q < 1) :
    ∃ x > 0, Z r x = q ∧ (∀ y > 0, y < x → q < Z r y) ∧ (∀ y > x, Z r y < q) := by
  have hn := Real.log_neg hq hq'
  obtain ⟨b, hb, ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((zlog_atBot h hr).eventually (eventually_le_atBot (log q)))).exists
  have hc : ContinuousOn (zlog r) (Icc 0 b) := (zlog_continuousOn h).mono (fun _ hy => hy.1)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hb.le hc
    (show log q ∈ Icc (zlog r b) (zlog r 0) from ⟨ht, by rw [zlog_zero]; exact hn.le⟩)
  have hx0 : 0 < x := hx.1.lt_of_ne (by rintro rfl; rw [zlog_zero] at he; exact hn.ne' he)
  have hxneg : zlog r x < 0 := he.trans_lt hn
  refine ⟨x, hx0, (exp_zlog h hx0).symm.trans ((congrArg exp he).trans (exp_log hq)), ?_, ?_⟩
  · intro y hy hyx
    have hylog : log q < zlog r y := by
      by_contra! hf
      exact (zlog_below_after h hr hy hyx (hf.trans_lt hn)).not_ge (hf.trans he.ge)
    exact (exp_log hq).symm.trans_lt ((exp_lt_exp.mpr hylog).trans_eq (exp_zlog h hy))
  · intro y hxy
    have hylog := (zlog_below_after h hr hx0 hxy hxneg).trans_eq he
    exact (exp_zlog h (hx0.trans hxy)).symm.trans_lt ((exp_lt_exp.mpr hylog).trans_eq (exp_log hq))

/-- Orders greater than two cross every level above one exactly once, upwards. -/
theorem Z_up_cross (h : r^2-1 ≠ 0) (hr : 2 < r) (hq : 1 < q) :
    ∃ x > 0, Z r x = q ∧ (∀ y > 0, y < x → Z r y < q) ∧ (∀ y > x, q < Z r y) := by
  have hp := Real.log_pos hq
  obtain ⟨b, hb, ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((zlog_atTop h hr).eventually (eventually_ge_atTop (log q)))).exists
  have hc : ContinuousOn (zlog r) (Icc 0 b) := (zlog_continuousOn h).mono (fun _ hy => hy.1)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb.le hc
    (show log q ∈ Icc (zlog r 0) (zlog r b) from ⟨by rw [zlog_zero]; exact hp.le, ht⟩)
  have hx0 : 0 < x := hx.1.lt_of_ne (by rintro rfl; rw [zlog_zero] at he; exact hp.ne he)
  have eq : Z r x = q := (exp_zlog h hx0).symm.trans
    ((congrArg exp he).trans (exp_log (zero_lt_one.trans hq)))
  exact ⟨x, hx0, eq, fun _ hy hyx => (Z_strictMono h hr.le hy hx0 hyx).trans_eq eq,
    fun _ hxy => eq.symm.trans_lt (Z_strictMono h hr.le hx0 (hx0.trans hxy) hxy)⟩

theorem Z_down_unique (h : r^2-1 ≠ 0) (hr : r < 2) (hq : 0 < q) (hq' : q < 1) :
    ∃! x, 0 < x ∧ Z r x = q := by
  obtain ⟨x, hx, eq, hl, hg⟩ := Z_down_cross h hr hq hq'
  refine ⟨x, ⟨hx, eq⟩, ?_⟩
  rintro y ⟨hy, he⟩
  exact le_antisymm (not_lt.mp fun lt => (hg y lt).ne he)
    (not_lt.mp fun lt => (hl y hy lt).ne' he)

theorem Z_up_unique (h : r^2-1 ≠ 0) (hr : 2 < r) (hq : 1 < q) :
    ∃! x, 0 < x ∧ Z r x = q := by
  obtain ⟨x, hx, eq, _, _⟩ := Z_up_cross h hr hq
  exact ⟨x, ⟨hx, eq⟩, fun _ hy => (Z_strictMono h hr.le).injOn hy.1 hx (hy.2.trans eq.symm)⟩

theorem Z_nonconstant (h : r^2-1 ≠ 0) : ∃ x > 0, ∃ y > x, Z r x ≠ Z r y := by
  rcases lt_or_ge r 2 with hr | hr
  · obtain ⟨x, hx, eq, _, hg⟩ := Z_down_cross (q := 1/2) h hr (by norm_num) (by norm_num)
    have lt : x < x+1 := by linarith
    exact ⟨x, hx, x+1, lt, (eq.symm ▸ hg _ lt : Z r (x+1) < Z r x).ne'⟩
  · exact ⟨1, by norm_num, 2, by norm_num, (Z_strictMono h hr
      (mem_Ioi.mpr (by norm_num : (0:ℝ) < 1)) (mem_Ioi.mpr (by norm_num : (0:ℝ) < 2))
      (by norm_num)).ne⟩

/-- At a fixed order the six-term expression cannot vanish identically. -/
theorem N₂_not_identically_zero (a : ℝ) (h : r^2-1 ≠ 0) : ∃ t > 1, N₂ a r t ≠ 0 := by
  by_contra! hz
  have eq (x : ℝ) (hx : 0 < x) : 1-a = a*Z r x := by
    have he := hz (exp x) (Real.one_lt_exp_iff.mpr hx)
    rw [N₂_kernel a h hx] at he
    have hp : 1-r^2 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp h).symm
    have hn : 2*(1-r^2)*(exp x)^2*(exp x)^r*J (-r) x ≠ 0 := by
      have hj := J_pos (neg_ok h) hx
      positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  obtain ⟨x, hx, y, hxy, hd⟩ := Z_nonconstant h
  have ha : a ≠ 0 := by
    intro he
    simpa [he] using eq x hx
  exact hd (mul_left_cancel₀ ha ((eq x hx).symm.trans (eq y (hx.trans hxy))))

/-- Shape lemma, including both endpoint limits and the strict orientation of crossing. -/
theorem Z_shape (h : r^2-1 ≠ 0) :
    Tendsto (Z r) (𝓝[>] 0) (𝓝 1) ∧
    (r < 2 → Tendsto (Z r) atTop (𝓝 0) ∧
      ∀ q : ℝ, 0 < q → q < 1 → ∃ x > 0, Z r x = q ∧
        (∀ y > 0, y < x → q < Z r y) ∧ (∀ y > x, Z r y < q)) ∧
    (2 ≤ r → StrictMonoOn (Z r) (Ioi 0)) ∧
    (r = 2 → Tendsto (Z r) atTop (𝓝 2)) ∧
    (2 < r → Tendsto (Z r) atTop atTop) :=
  ⟨Z_zero_right h, fun hr => ⟨Z_tendsto_zero h hr, fun _ => Z_down_cross h hr⟩,
    Z_strictMono h, fun e => e.symm ▸ Z_two_atTop, Z_atTop h⟩

end Ratio132
