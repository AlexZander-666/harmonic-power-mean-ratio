import ZCross132
import ProfileTail132

/-! Monotone turns and strict crossings, including the case of a limiting threshold. -/
noncomputable section
open Real Set Filter Topology
namespace Ratio132

/-- A single minimum on the half-line, with a strictly positive derivative after the turn. -/
def Valley (f : ℝ → ℝ) : Prop :=
  ∃ m > 1, StrictAntiOn f (Icc 1 m) ∧ StrictMonoOn f (Ici m) ∧
    ∀ x > m, 0 < deriv f x

variable {f : ℝ → ℝ} {a p t : ℝ}

theorem valley_of_deriv (hc : ContinuousOn f (Ici 1)) {m : ℝ} (hm : 1 < m)
    (hl : ∀ x, 1 < x → x < m → deriv f x < 0)
    (hr : ∀ x > m, 0 < deriv f x) : Valley f := by
  refine ⟨m, hm, ?_, ?_, hr⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (fun _ hx => hx.1))
    rw [interior_Icc]
    exact fun _ hx => hl _ hx.1 hx.2
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr hm.le))
    rw [interior_Ici]
    exact hr

theorem Valley.cross (hv : Valley f) (hc : ContinuousOn f (Ici 1))
    (ht : ∀ᶠ y in atTop, f 1 < f y) :
    ∃ t > 1, f t = f 1 ∧ (∀ x, 1 < x → x < t → f x < f 1) ∧
      (∀ x > t, f 1 < f x) ∧ 0 < deriv f t := by
  obtain ⟨m, hm, hl, hr, hd⟩ := hv
  have hm' : f m < f 1 := hl (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm
  obtain ⟨b, hb, hfb⟩ := ((eventually_gt_atTop m).and ht).exists
  have hc' : ContinuousOn f (Icc m b) := hc.mono (fun _ hx => hm.le.trans hx.1)
  obtain ⟨t, hx, he⟩ := intermediate_value_Icc hb.le hc'
    (show f 1 ∈ Icc (f m) (f b) from ⟨hm'.le, hfb.le⟩)
  have hmt := hx.1.lt_of_ne (by rintro rfl; exact hm'.ne he)
  refine ⟨t, hm.trans hmt, he, ?_, ?_, hd t hmt⟩
  · intro x h1 h2
    rcases le_total x m with h | h
    · exact hl (left_mem_Icc.mpr hm.le) ⟨h1.le, h⟩ h1
    · exact (hr h hmt.le h2).trans_eq he
  · intro x h
    exact he.symm.trans_lt (hr hmt.le (hmt.trans h).le h)

theorem Valley.below (hv : Valley f) {L : ℝ} (ht : Tendsto f atTop (𝓝 L))
    (hL : L ≤ f 1) : ∀ x > 1, f x < f 1 := by
  obtain ⟨m, hm, hl, hr, _⟩ := hv
  intro x hx
  rcases le_total x m with h | h
  · exact hl (left_mem_Icc.mpr hm.le) ⟨hx.le, h⟩ hx
  · have hx' : x < x+1 := by linarith
    have hy := h.trans hx'.le
    have hy' : f (x+1) ≤ L := by
      apply ge_of_tendsto ht
      filter_upwards [eventually_gt_atTop (x+1)] with z hz
      exact (hr hy (hy.trans hz.le) hz).le
    exact (hr h hy hx').trans_le (hy'.trans hL)

/-- Upward crossing on the admissible interval, with a simple root. -/
def WUp (a p : ℝ) : Prop :=
  ∃ t, onlyRoot a p t ∧ (∀ x, 1 < x → x < t → W a p x < 1) ∧
    (∀ x > t, 1 < W a p x) ∧ 0 < deriv (W a p) t

/-- Downward crossing on the admissible interval, with a simple root. -/
def WDown (a p : ℝ) : Prop :=
  ∃ t, onlyRoot a p t ∧ (∀ x, 1 < x → x < t → 1 < W a p x) ∧
    (∀ x > t, W a p x < 1) ∧ deriv (W a p) t < 0

theorem W_one (a p : ℝ) : W a p 1 = 1 := by
  have e : U a p 1 = 1 := by simp [U]
  have m : M a p 1 = 1 := by simp [M, e]
  rw [W, e, m]
  simp only [C, one_rpow]
  ring

theorem root_iff_W (ha : 0 < a) (hb : a < 1) (ht : 1 < t) :
    root a p t ↔ W a p t = 1 := by
  rw [root, and_iff_right ht, W_eq p ha hb (by linarith), div_eq_iff (by linarith), one_mul]

theorem hasW_log_factor (p : ℝ) (ha : 0 < a) (hb : a < 1) (ht : 0 < t) :
    HasDerivAt (W a p)
      (W a p t * (a*(1-a)*N₂ a p t/(t^2*(t+1)*C a p t*U a p t))) t := by
  have hd := (hasLogW p ha hb ht).exp
  rw [exp_log (W_pos p ha hb ht)] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with x hx
  exact (exp_log (W_pos p ha hb hx)).symm

theorem W_continuousOn (p : ℝ) (ha : 0 < a) (hb : a < 1) :
    ContinuousOn (W a p) (Ici 1) :=
  fun _ hx => (hasW_log_factor p ha hb (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt

theorem W_deriv_factor (ha : 0 < a) (hb : a < 1) (h : p^2-1 ≠ 0) (ht : 1 < t) :
    ∃ k > 0, deriv (W a p) t = k*((1-p^2)*((1-a)/a-Z p (log t))) := by
  have ht0 := zero_lt_one.trans ht
  have hj := J_pos (neg_ok h) (log_pos ht)
  have hw := W_pos p ha hb ht0
  have hc := C_pos p ha hb ht0
  have hu := U_pos p ha hb ht0
  have hb' := sub_pos.mpr hb
  have hn := N₂_kernel a h (log_pos ht)
  rw [exp_log ht0] at hn
  refine ⟨W a p t * (a*(1-a)*(2*t^2*t^p*J (-p) (log t)*a)/(t^2*(t+1)*C a p t*U a p t)),
    by positivity, ?_⟩
  rw [(hasW_log_factor p ha hb ht0).deriv, hn]
  field_simp

theorem WUp_of_valley (ha : 0 < a) (hb : a < 1) (hv : Valley (W a p))
    (ht : ∀ᶠ y in atTop, 1 < W a p y) : WUp a p := by
  have h := hv.cross (W_continuousOn p ha hb) (by rwa [W_one])
  rw [W_one] at h
  obtain ⟨x, hx, he, hl, hr, hd⟩ := h
  refine ⟨x, ⟨(root_iff_W ha hb hx).mpr he, ?_⟩, hl, hr, hd⟩
  intro y hy
  have eq := (root_iff_W ha hb hy.1).mp hy
  exact le_antisymm (not_lt.mp fun lt => (hr y lt).ne' eq)
    (not_lt.mp fun lt => (hl y hy.1 lt).ne eq)

theorem WDown_of_peak (ha : 0 < a) (hb : a < 1) (hv : Valley (fun x => -W a p x))
    (ht : ∀ᶠ y in atTop, W a p y < 1) : WDown a p := by
  have h := hv.cross (W_continuousOn p ha hb).neg (by simpa only [W_one, neg_lt_neg_iff])
  simp only [W_one, neg_inj, neg_lt_neg_iff, deriv.fun_neg, neg_pos] at h
  obtain ⟨x, hx, he, hl, hr, hd⟩ := h
  refine ⟨x, ⟨(root_iff_W ha hb hx).mpr he, ?_⟩, hl, hr, hd⟩
  intro y hy
  have eq := (root_iff_W ha hb hy.1).mp hy
  exact le_antisymm (not_lt.mp fun lt => (hr y lt).ne eq)
    (not_lt.mp fun lt => (hl y hy.1 lt).ne' eq)

end Ratio132
