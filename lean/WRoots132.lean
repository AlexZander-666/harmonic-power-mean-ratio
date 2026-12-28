import WBranches132

/-! Complete classification of the equation W=1 on t>1 for the two extremal weights. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132
variable {a p : ℝ}

theorem small_gamma (ha : 0 < a) (hc : a ≤ 1/3) : 2 < gamma a := by
  have hb : a < 1 := by linarith
  apply (compare_gamma ha hb).1.mpr
  have he : 0 < a^2-3*a+1 := by nlinarith [sq_pos_of_pos ha]
  nlinarith [mul_pos (sub_pos.mpr hb) he]

theorem large_gamma (hd : 2/3 ≤ a) (hb : a < 1) : gamma a < 2 := by
  have ha : 0 < a := by linarith
  apply (compare_gamma ha hb).2.mpr
  have he : a^2-3*a+1 < 0 := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hb) he]

private theorem tail_above_iff (ha : 0 < a) (hb : a < 1) (hp : 0 < p) :
    1 < (2-a)*a^(1/p) ↔ gamma a < p := by
  have hh := log_pos (show 1 < 2-a by linarith)
  have h2 : 0 < 2-a := by linarith
  rw [← log_pos_iff (by positivity), log_tail ha hb hp, div_pos_iff_of_pos_right hp,
    mul_pos_iff_of_pos_right hh, sub_pos]

private theorem tail_below_iff (ha : 0 < a) (hb : a < 1) (hp : 0 < p) :
    (2-a)*a^(1/p) < 1 ↔ p < gamma a := by
  have hh := log_pos (show 1 < 2-a by linarith)
  have h2 : 0 < 2-a := by linarith
  rw [← log_neg_iff (by positivity), log_tail ha hb hp, div_lt_iff₀ hp, zero_mul,
    ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hh, neg_pos, sub_neg]

/-- One large coordinate. All upward crossings, including their strict orientations. -/
theorem W_small_up (ha : 0 < a) (hc : a ≤ 1/3) (hp : gamma a < p) : WUp a p := by
  have hb : a < 1 := by linarith
  have hp' := (small_gamma ha hc).trans hp
  apply WUp_of_valley ha hb (W_small_valley ha hc hp')
  exact (W_tail_gt_one ha hb (by linarith : 1 < p)).eventually
    (eventually_gt_nhds ((tail_above_iff ha hb (by linarith : 0 < p)).mpr hp))

theorem W_small_above (ha : 0 < a) (hc : a ≤ 1/3) (hp : -1 < p) (hp' : p < 1) :
    ∀ t > 1, 1 < W a p t := by
  intro t ht
  exact (W_one a p).symm.trans_lt (W_small_mono ha hc hp hp' (mem_Ici.mpr le_rfl) ht.le ht)

theorem W_small_below (ha : 0 < a) (hc : a ≤ 1/3) (hp : p < -1 ∨ 1 < p)
    (hp' : p ≤ gamma a) : ∀ t > 1, W a p t < 1 := by
  intro t ht
  rcases le_or_gt p 2 with hl | hg
  · exact (W_small_anti ha hc hp hl (mem_Ici.mpr le_rfl) ht.le ht).trans_eq (W_one a p)
  · have hb : a < 1 := by linarith
    have hp0 : 0 < p := by linarith
    have hL := not_lt.mp (mt (tail_above_iff ha hb hp0).mp hp'.not_gt)
    exact ((W_small_valley ha hc hg).below (W_tail_gt_one ha hb (by linarith : 1 < p))
      (by rwa [W_one]) t ht).trans_eq (W_one a p)

/-- One small coordinate. The whole open range between orders -1 and 1 includes order zero. -/
theorem W_large_up (hd : 2/3 ≤ a) (hb : a < 1) (hp : -1 < p) (hp' : p < 1) :
    WUp a p := by
  have ha : 0 < a := by linarith
  apply WUp_of_valley ha hb (W_large_valley hd hb hp hp')
  rcases lt_or_ge p 0 with hn | hn
  · have hs : 1+1/p < 0 := by
      have hh : 1/p < -1 := (div_lt_iff_of_neg hn).mpr (by linarith)
      linarith
    have ht := one_lt_rpow_of_pos_of_lt_one_of_neg (sub_pos.mpr hb) (by linarith) hs
    exact (W_tail_neg hb hn).eventually (eventually_gt_nhds ht)
  · exact (W_tail_mid ha hb hn hp').eventually (eventually_gt_atTop 1)

theorem W_large_down (hd : 2/3 ≤ a) (hb : a < 1) (hp : p < -1 ∨ 1 < p)
    (hp' : p < gamma a) : WDown a p := by
  have ha : 0 < a := by linarith
  apply WDown_of_peak ha hb (W_large_peak hd hb hp (hp'.trans (large_gamma hd hb)))
  rcases hp with hn | hg
  · have hn' : p < 0 := by linarith
    have hs : 0 < 1+1/p := by
      have hh : -1 < 1/p := (lt_div_iff_of_neg hn').mpr (by linarith)
      linarith
    have ht := rpow_lt_one (sub_pos.mpr hb).le (by linarith) hs
    exact (W_tail_neg hb hn').eventually (eventually_lt_nhds ht)
  · exact (W_tail_gt_one ha hb hg).eventually (eventually_lt_nhds
      ((tail_below_iff ha hb (by linarith : 0 < p)).mpr hp'))

theorem W_large_above (hd : 2/3 ≤ a) (hb : a < 1) (hp : gamma a ≤ p) :
    ∀ t > 1, 1 < W a p t := by
  intro t ht
  rcases le_or_gt 2 p with hg | hl
  · exact (W_one a p).symm.trans_lt (W_large_mono hd hb hg (mem_Ici.mpr le_rfl) ht.le ht)
  · have ha : 0 < a := by linarith
    have hp' := (gamma_gt_one ha hb).trans_le hp
    have hp0 := zero_lt_one.trans hp'
    have hL := not_lt.mp (mt (tail_below_iff ha hb hp0).mp hp.not_gt)
    have ht' := (W_large_peak hd hb (Or.inr hp') hl).below (W_tail_gt_one ha hb hp').neg
      (by simpa only [W_one, neg_le_neg_iff] using hL) t ht
    simpa only [W_one, neg_lt_neg_iff] using ht'

end Ratio132
