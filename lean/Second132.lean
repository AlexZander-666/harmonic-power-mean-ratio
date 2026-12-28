import Tangent132
import Mathlib.Analysis.Calculus.LHopital

/-! A stationary scalar term along a path differentiable only at zero. -/
noncomputable section
namespace Ratio132
open Filter
open scoped Topology

theorem quadratic_stationary {f d : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ y in 𝓝 a, HasDerivAt f (d y) y) (hd : HasDerivAt d b a) (hz : d a = 0) :
    Tendsto (fun y ↦ (f y - f a)/(y-a)^2) (𝓝[≠] a) (𝓝 (b/2)) := by
  have h1 : ∀ᶠ y in 𝓝[≠] a, HasDerivAt (fun z ↦ f z - f a) (d y) y := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf] with y hy
    exact hy.sub_const _
  have h2 : ∀ᶠ y in 𝓝[≠] a, HasDerivAt (fun z ↦ (z-a)^2) (2*(y-a)) y := by
    filter_upwards with y
    simpa [Pi.pow_apply] using!  (((hasDerivAt_id' y).sub_const a).pow 2)
  have hne : ∀ᶠ y in 𝓝[≠] a, 2*(y-a) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy)
  have ht : Tendsto (fun y ↦ f y-f a) (𝓝[≠] a) (𝓝 0) := by
    simpa using (hf.self_of_nhds.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))).sub_const (f a)
  have hu : Tendsto (fun y ↦ (y-a)^2) (𝓝[≠] a) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[≠] a) (𝓝 a) from tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE h1 h2 hne ht hu ?_
  apply ((hasDerivAt_iff_tendsto_slope.mp hd).div_const (2 : ℝ)).congr'
  filter_upwards with y
  rw [slope_def_field,hz,sub_zero, div_div, mul_comm]

theorem quadratic_path {f d g : ℝ → ℝ} {a b v : ℝ}
    (hf : ∀ᶠ y in 𝓝 a, HasDerivAt f (d y) y) (hd : HasDerivAt d b a) (hz : d a = 0)
    (hg : HasDerivAt g v 0) (h0 : g 0 = a) :
    Tendsto (fun t ↦ (f (g t) - f a)/t^2) (𝓝[≠] 0) (𝓝 (b/2 * v^2)) := by
  let q := Function.update (fun y ↦ (f y-f a)/(y-a)^2) a (b/2)
  have hq : ContinuousAt q a := continuousAt_update_same.mpr (quadratic_stationary hf hd hz)
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 a) := h0 ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t ↦ q (g t)) (𝓝[≠] 0) (𝓝 (b/2)) := by
    have h := hq.tendsto.comp ht
    rw [show q a = b/2 by simp [q]] at h
    exact h
  apply (hu.mul ((hasDerivAt_iff_tendsto_slope.mp hg).pow 2)).congr'
  filter_upwards with t
  rw [slope_def_field,h0, sub_zero]
  by_cases h : g t = a
  · simp [h]
  · unfold q
    rw [Function.update_of_ne h, div_pow, div_mul_div_comm, mul_comm (f (g t) - f a), mul_div_mul_left]
    exact pow_ne_zero _ (sub_ne_zero.mpr h)

end Ratio132
