import Curvature132
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv

/-! A maximum principle for the signed curvature and its concavity consequence.
The endpoint hypotheses are made explicit. -/
noncomputable section
open Set Filter Topology
namespace Ratio132

theorem no_pos_peak {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : f 0 ≤ 0)
    (ht : ∀ x > 0, ∃ y > x, f y ≤ 0)
    (hs : ∀ x > 0, 0 < f x → 0 < deriv (deriv f) x) :
    ∀ x > 0, f x ≤ 0 := by
  intro x hx
  by_contra! hfx
  obtain ⟨y, hxy, hy⟩ := ht x hx
  have hy0 := hx.trans hxy
  have hc' : ContinuousOn f (Icc 0 y) := hc.mono (fun _ hw => hw.1)
  obtain ⟨z, hz, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy0.le) hc'
  have hzpos : 0 < f z := hfx.trans_le (hm (show x ∈ Icc 0 y from ⟨hx.le,hxy.le⟩))
  have hz0 : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; exact h0.not_gt hzpos)
  have hzy : z < y := lt_of_le_of_ne hz.2 (by rintro rfl; exact hy.not_gt hzpos)
  have hmax := hm.isLocalMax (Icc_mem_nhds hz0 hzy)
  have hsecond := hs z hz0 hzpos
  have hmin := isLocalMin_of_deriv_deriv_pos hsecond hmax.deriv_eq_zero
    (hc.continuousAt (Ici_mem_nhds hz0))
  have he : f =ᶠ[𝓝 z] (fun _ => f z) := by
    have hL : ∀ᶠ w in 𝓝 z, f z ≤ f w := hmin
    have hR : ∀ᶠ w in 𝓝 z, f w ≤ f z := hmax
    filter_upwards [hL, hR] with w hw hw'
    exact le_antisymm hw' hw
  rw [he.deriv.deriv_eq] at hsecond
  simp at hsecond

theorem no_neg_valley {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0)) (h0 : 0 ≤ f 0)
    (ht : ∀ x > 0, ∃ y > x, 0 ≤ f y)
    (hs : ∀ x > 0, f x < 0 → deriv (deriv f) x < 0) :
    ∀ x > 0, 0 ≤ f x := by
  have ht' : ∀ x > 0, ∃ y > x, -f y ≤ 0 := by
    intro x hx
    obtain ⟨y,hxy,hy⟩ := ht x hx
    exact ⟨y,hxy,neg_nonpos.mpr hy⟩
  have hs' : ∀ x > 0, 0 < -f x → 0 < deriv (deriv (fun t => -f t)) x := by
    intro x hx hp
    simpa using hs x hx (neg_pos.mp hp)
  intro x hx
  exact neg_nonpos.mp (no_pos_peak hc.neg (neg_nonpos.mpr h0) ht' hs' x hx)

theorem dev_zero (r : ℝ) : dev r 0 = 0 := by simp [dev,ell,J_zero]

theorem dev_concave {r : ℝ} (h : r^2-1 ≠ 0)
    (hc : ContinuousOn (dev r) (Ici 0))
    (ht : ∀ x > 0, ∃ y > x, dev r y ≤ 0) :
    ConcaveOn ℝ (Ici 0) (dev r) := by
  have hp := no_pos_peak hc (dev_zero r).le ht
    (fun _ hx => (dev_curvature_sign h hx).1.mpr)
  apply concaveOn_of_deriv2_nonpos (convex_Ici 0) hc
  · rw [interior_Ici]
    exact fun _ hx => (has_dev h hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun _ hx => (has_second_dev h hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    exact not_lt.mp fun hh => (hp x hx).not_gt ((dev_curvature_sign h hx).1.mp hh)

theorem dev_convex {r : ℝ} (h : r^2-1 ≠ 0)
    (hc : ContinuousOn (dev r) (Ici 0))
    (ht : ∀ x > 0, ∃ y > x, 0 ≤ dev r y) :
    ConvexOn ℝ (Ici 0) (dev r) := by
  have hp := no_neg_valley hc (dev_zero r).ge ht
    (fun _ hx => (dev_curvature_sign h hx).2.mpr)
  apply convexOn_of_deriv2_nonneg (convex_Ici 0) hc
  · rw [interior_Ici]
    exact fun _ hx => (has_dev h hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun _ hx => (has_second_dev h hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    exact not_lt.mp fun hh => (hp x hx).not_gt ((dev_curvature_sign h hx).2.mp hh)

/-- A concave graph starting at zero can attain a negative level at most once.
In fact every later value is strictly lower. -/
theorem below_after {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) (h0 : f 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hn : f x < 0) : f y < f x := by
  have hy := hx.trans hxy
  have hq : x/y < 1 := (div_lt_one hy).mpr hxy
  have he := hf.2 (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (show y ∈ Ici 0 from Set.mem_Ici.mpr hy.le)
    (sub_nonneg.mpr hq.le) (div_nonneg hx.le hy.le) (sub_add_cancel 1 (x/y))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hy.ne', h0] at he
  have hlt : x/y * f x > f x := by nlinarith
  exact lt_of_not_ge fun hle => hlt.not_ge ((mul_le_mul_of_nonneg_left hle
    (div_nonneg hx.le hy.le)).trans he)

end Ratio132
