import WTurn132

/-! Derivative signs for the two endpoint multiplicities. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {a p t : ℝ}

private theorem small_factor (ha : 0 < a) (hc : a ≤ 1/3) (h : p^2-1 ≠ 0)
    (hp : p ≤ 2) (ht : 1 < t) : 0 < (1-a)/a-Z p (log t) :=
  sub_pos.mpr ((Z_lt_two h hp (log_pos ht)).trans_le ((le_div_iff₀ ha).mpr (by linarith)))

theorem W_small_mono (ha : 0 < a) (hc : a ≤ 1/3) (hp : -1 < p) (hp' : p < 1) :
    StrictMonoOn (W a p) (Ici 1) := by
  have hb : a < 1 := by linarith
  have hs : 0 < 1-p^2 := by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hp)]
  have h : p^2-1 ≠ 0 := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (W_continuousOn p ha hb)
  rw [interior_Ici]
  intro x hx
  obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (mem_Ioi.mp hx)
  rw [he]
  exact mul_pos hk (mul_pos hs (small_factor ha hc h (by linarith) hx))

theorem W_small_anti (ha : 0 < a) (hc : a ≤ 1/3) (hp : p < -1 ∨ 1 < p) (hp' : p ≤ 2) :
    StrictAntiOn (W a p) (Ici 1) := by
  have hb : a < 1 := by linarith
  have hs : 1-p^2 < 0 := by rcases hp with ht|ht <;> nlinarith
  have h : p^2-1 ≠ 0 := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (W_continuousOn p ha hb)
  rw [interior_Ici]
  intro x hx
  obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (mem_Ioi.mp hx)
  rw [he]
  exact mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos hs (small_factor ha hc h hp' hx))

theorem W_large_mono (hd : 2/3 ≤ a) (hb : a < 1) (hp : 2 ≤ p) :
    StrictMonoOn (W a p) (Ici 1) := by
  have ha : 0 < a := by linarith
  have hs : 1-p^2 < 0 := by nlinarith
  have h : p^2-1 ≠ 0 := by linarith
  have hq : (1-a)/a < 1 := (div_lt_iff₀ ha).mpr (by linarith)
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (W_continuousOn p ha hb)
  rw [interior_Ici]
  intro x hx
  obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (mem_Ioi.mp hx)
  rw [he]
  exact mul_pos hk (mul_pos_of_neg_of_neg hs (sub_neg.mpr
    (hq.trans (Z_gt_one h hp (log_pos hx)))))

theorem W_small_valley (ha : 0 < a) (hc : a ≤ 1/3) (hp : 2 < p) : Valley (W a p) := by
  have hb : a < 1 := by linarith
  have hs : 1-p^2 < 0 := by nlinarith
  have h : p^2-1 ≠ 0 := by linarith
  have hq : 1 < (1-a)/a := (lt_div_iff₀ ha).mpr (by linarith)
  obtain ⟨u, hu, _, hl, hr⟩ := Z_up_cross h hp hq
  have hm := Real.one_lt_exp_iff.mpr hu
  apply valley_of_deriv (W_continuousOn p ha hb) hm
  · intro x hx hxu
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h hx
    have lt := hl _ (log_pos hx) ((log_lt_iff_lt_exp (zero_lt_one.trans hx)).mpr hxu)
    rw [he]
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos hs (sub_pos.mpr lt))
  · intro x hx
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (hm.trans hx)
    have lt := hr _ ((lt_log_iff_exp_lt (zero_lt_one.trans (hm.trans hx))).mpr hx)
    rw [he]
    exact mul_pos hk (mul_pos_of_neg_of_neg hs (sub_neg.mpr lt))

private theorem large_turn (hd : 2/3 ≤ a) (hb : a < 1) (h : p^2-1 ≠ 0) (hp : p < 2) :
    ∃ m > 1, (∀ x, 1 < x → x < m → (1-a)/a < Z p (log x)) ∧
      (∀ x > m, Z p (log x) < (1-a)/a) := by
  have ha : 0 < a := by linarith
  have hq : 0 < (1-a)/a := div_pos (sub_pos.mpr hb) ha
  have hq' : (1-a)/a < 1 := (div_lt_iff₀ ha).mpr (by linarith)
  obtain ⟨u, hu, _, hl, hr⟩ := Z_down_cross h hp hq hq'
  have hm := Real.one_lt_exp_iff.mpr hu
  exact ⟨exp u, hm, fun _ hx hxu =>
    hl _ (log_pos hx) ((log_lt_iff_lt_exp (zero_lt_one.trans hx)).mpr hxu),
    fun _ hx => hr _ ((lt_log_iff_exp_lt (zero_lt_one.trans (hm.trans hx))).mpr hx)⟩

theorem W_large_valley (hd : 2/3 ≤ a) (hb : a < 1) (hp : -1 < p) (hp' : p < 1) :
    Valley (W a p) := by
  have ha : 0 < a := by linarith
  have hs : 0 < 1-p^2 := by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hp)]
  have h : p^2-1 ≠ 0 := by linarith
  obtain ⟨m, hm, hl, hr⟩ := large_turn hd hb h (by linarith)
  apply valley_of_deriv (W_continuousOn p ha hb) hm
  · intro x hx hxm
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h hx
    rw [he]
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hs (sub_neg.mpr (hl x hx hxm)))
  · intro x hx
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (hm.trans hx)
    rw [he]
    exact mul_pos hk (mul_pos hs (sub_pos.mpr (hr x hx)))

theorem W_large_peak (hd : 2/3 ≤ a) (hb : a < 1) (hp : p < -1 ∨ 1 < p) (hp' : p < 2) :
    Valley (fun x => -W a p x) := by
  have ha : 0 < a := by linarith
  have hs : 1-p^2 < 0 := by rcases hp with ht|ht <;> nlinarith
  have h : p^2-1 ≠ 0 := by linarith
  obtain ⟨m, hm, hl, hr⟩ := large_turn hd hb h hp'
  apply valley_of_deriv (f := fun x => -W a p x) (W_continuousOn p ha hb).neg hm
  · intro x hx hxm
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h hx
    rw [deriv.fun_neg, he, neg_neg_iff_pos]
    exact mul_pos hk (mul_pos_of_neg_of_neg hs (sub_neg.mpr (hl x hx hxm)))
  · intro x hx
    obtain ⟨k, hk, he⟩ := W_deriv_factor ha hb h (hm.trans hx)
    rw [deriv.fun_neg, he, neg_pos]
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos hs (sub_pos.mpr (hr x hx)))

end Ratio132
