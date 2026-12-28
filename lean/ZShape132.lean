import Order132

/-! Shape of the extended logarithm and of the kernel quotient. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {r u : ℝ}

theorem ell_concave (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) :
    ConcaveOn ℝ (Ici 0) (ell r) := by
  have hi : ConcaveOn ℝ (Ici (0:ℝ)) id := concaveOn_id (convex_Ici _)
  have hc := (dev_concave_of_lt_three h hr hr3).add
    (hi.smul (show 0 ≤ 2*r/3 by positivity))
  have e : (dev r + fun x => (2*r/3) • id x) = ell r := by
    funext x
    simp [dev]
  rwa [e] at hc

theorem zlog_concave (h : r^2-1 ≠ 0) (hr : 0 < r) (hr3 : r < 3) :
    ConcaveOn ℝ (Ici 0) (zlog r) :=
  (ell_concave h hr hr3).sub (convexOn_id (convex_Ici _))

private theorem mono_of_concave_unbounded {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) f)
    (ht : Tendsto f atTop atTop) : StrictMonoOn f (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨z, hyz, hfz⟩ := ((eventually_gt_atTop y).and
    (ht.eventually (eventually_gt_atTop (f y)))).exists
  have hs := hc.slope_anti_adjacent (mem_Ici.mpr (mem_Ioi.mp hx).le)
    (mem_Ici.mpr ((mem_Ioi.mp hy).trans hyz).le) hxy hyz
  have hp := (div_pos (sub_pos.mpr hfz) (sub_pos.mpr hyz)).trans_le hs
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hp)

theorem zlog_atTop (h : r^2-1 ≠ 0) (hr : 2 < r) : Tendsto (zlog r) atTop atTop := by
  simpa only [one_mul] using!
    (ell_sub_atTop (c := 1) h (by linarith) (by linarith))

theorem Z_atTop (h : r^2-1 ≠ 0) (hr : 2 < r) : Tendsto (Z r) atTop atTop := by
  apply (Real.tendsto_exp_atTop.comp (zlog_atTop h hr)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact exp_zlog h hx

private theorem dev_mono (h : r^2-1 ≠ 0) (hr : 3 < r) : MonotoneOn (dev r) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e | lt
  · rw [e]
  have hs := (dev_convex_of_three_lt h hr).slope_mono_adjacent
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mem_Ioi.mp hy).le) (mem_Ioi.mp hx) lt
  rw [dev_zero, sub_zero, sub_zero] at hs
  have hp := (div_nonneg (dev_nonneg h hr (mem_Ioi.mp hx)) (mem_Ioi.mp hx).le).trans hs
  rw [le_div_iff₀ (sub_pos.mpr lt), zero_mul] at hp
  exact sub_nonneg.mp hp

theorem Z_strictMono (h : r^2-1 ≠ 0) (hr : 2 ≤ r) : StrictMonoOn (Z r) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rcases hr.eq_or_lt with e | lt
  · subst r
    rw [Z_two hx, Z_two hy, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_lt_exp.mpr hxy]
  rcases lt_trichotomy r 3 with hl | he | hg
  · rw [← exp_zlog h hx, ← exp_zlog h hy, exp_lt_exp]
    exact mono_of_concave_unbounded (zlog_concave h (by linarith) hl)
      (zlog_atTop h lt) hx hy hxy
  · subst r
    rw [Z_three hx, Z_three hy, exp_lt_exp]
    exact hxy
  · rw [← exp_zlog h hx, ← exp_zlog h hy, exp_lt_exp]
    have hd := dev_mono h hg (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hxy.le
    unfold dev at hd
    unfold zlog
    linarith [mul_pos (show 0 < 2*r/3-1 by linarith) (sub_pos.mpr hxy)]

theorem Z_gt_one (h : r^2-1 ≠ 0) (hr : 2 ≤ r) (hu : 0 < u) : 1 < Z r u := by
  have h2 : 1 < Z 2 u := by
    rw [Z_two hu, lt_div_iff₀ (by positivity)]
    linarith [Real.one_lt_exp_iff.mpr hu]
  rcases hr.eq_or_lt with e | lt
  · rwa [← e]
  · exact h2.trans (Z_order (by norm_num) h lt hu)

private theorem ell_plus_strictMono (h : r^2-1 ≠ 0) (hr : 0 < r) :
    StrictMonoOn (fun x => ell r x + x) (Ioi 0) := by
  rcases lt_or_ge r 2 with hl | hg
  · apply mono_of_concave_unbounded
      ((ell_concave h hr (by linarith)).add (concaveOn_id (convex_Ici _)))
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hp := Real.log_lt_log (J_pos (neg_ok h) hx)
      (J_order (neg_ok h) h (by linarith) hx)
    change x ≤ ell r x + x
    unfold ell
    linarith
  · intro x hx y hy hxy
    have hv := Z_strictMono h hg hx hy hxy
    rw [← exp_zlog h (mem_Ioi.mp hx), ← exp_zlog h (mem_Ioi.mp hy), exp_lt_exp] at hv
    unfold zlog at hv
    linarith

theorem zlog_strictAnti (h : r^2-1 ≠ 0) (hr : r ≤ 0) : StrictAntiOn (zlog r) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hr.eq_or_lt with e | lt
  · subst r
    simpa [zlog, ell] using hxy
  · have hh := ell_plus_strictMono (neg_ok h) (neg_pos.mpr lt) hx hy hxy
    simp only [ell, neg_neg] at hh
    unfold zlog ell
    linarith

theorem Z_strictAnti (h : r^2-1 ≠ 0) (hr : r ≤ 0) : StrictAntiOn (Z r) (Ioi 0) := by
  intro x hx y hy hxy
  rw [← exp_zlog h (mem_Ioi.mp hx), ← exp_zlog h (mem_Ioi.mp hy), exp_lt_exp]
  exact zlog_strictAnti h hr hx hy hxy

theorem zlog_atBot (h : r^2-1 ≠ 0) (hr : r < 2) : Tendsto (zlog r) atTop atBot := by
  rcases lt_or_ge 0 r with hp | hn
  · simpa only [one_mul] using! (ell_sub_atBot (c := 1) h hp (by norm_num) (by linarith))
  apply tendsto_atBot_mono' atTop _ tendsto_neg_atTop_atBot
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change zlog r x ≤ -x
  rw [← Real.exp_le_exp, exp_zlog h hx, ← Z_zero_order hx]
  rcases hn.eq_or_lt with e | lt
  · rw [e]
  · exact (Z_order h (by norm_num) lt hx).le

theorem Z_tendsto_zero (h : r^2-1 ≠ 0) (hr : r < 2) : Tendsto (Z r) atTop (𝓝 0) := by
  apply (Real.tendsto_exp_atBot.comp (zlog_atBot h hr)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact exp_zlog h hx

end Ratio132
