import LayerOrder132
import Mathlib.Analysis.Calculus.MeanValue

/-! Secant inequalities for the squared-coordinate multiplier equation. -/
noncomputable section
namespace Ratio132
open Finset
variable {n : ℕ} {S T p u v w l m : ℝ} {x : Fin n → ℝ}

def curveSlope (p z : ℝ) := ((p+1)/2) * z ^ ((p+1)/2-1)

theorem curve_equation (hu : 0 < u) (he : u ^ (p-1) = l - m*(u ^ 2)⁻¹) :
    (u ^ 2) ^ ((p+1)/2) = l * u ^ 2 - m := by
  rw [← Real.rpow_natCast_mul hu.le, Nat.cast_ofNat,
    show 2 * ((p+1)/2) = (p-1)+2 by ring, Real.rpow_add hu, he, Real.rpow_two]
  have hu' := hu.ne'
  field_simp

theorem curve_increasing (hp : p < -1 ∨ 1 < p) (hu : 0 < u) (huv : u < v) :
    curveSlope p u < curveSlope p v := by
  unfold curveSlope
  rcases hp with hp | hp
  · exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hu huv (by linarith)) (by linarith)
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu.le huv (by linarith)) (by linarith)

theorem curve_decreasing (hp : -1 < p ∧ p < 1) (hu : 0 < u) (huv : u < v) :
    curveSlope p v < curveSlope p u := by
  unfold curveSlope
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hu huv (by linarith)) (by linarith)

theorem curve_secant (hu : 0 < u) (huv : u < v)
    (he : u ^ ((p+1)/2) = l * u - m) (hf : v ^ ((p+1)/2) = l * v - m) :
    ∃ z ∈ Set.Ioo u v, curveSlope p z = l := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t ^ ((p+1)/2)) (curveSlope p)
    huv (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hu.trans_le ht.1).ne')
    (fun _ ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu.trans ht.1).ne'))
  refine ⟨z,hz,h.trans ?_⟩
  rw [hf, he, div_eq_iff (sub_ne_zero.mpr huv.ne')]
  ring

theorem curve_bracket (hp : p ≠ -1) (hp' : p ≠ 1) (hu : 0 < u) (huv : u < v)
    (he : u ^ ((p+1)/2) = l * u - m) (hf : v ^ ((p+1)/2) = l * v - m) :
    ((p < -1 ∨ 1 < p) ∧ curveSlope p u < l ∧ l < curveSlope p v) ∨
    ((-1 < p ∧ p < 1) ∧ curveSlope p v < l ∧ l < curveSlope p u) := by
  obtain ⟨z,⟨huz,hzv⟩,rfl⟩ := curve_secant hu huv he hf
  by_cases h : p < -1 ∨ 1 < p
  · exact Or.inl ⟨h,curve_increasing h hu huz, curve_increasing h (hu.trans huz) hzv⟩
  · have hh : -1 < p ∧ p < 1 :=
      ⟨(lt_or_gt_of_ne hp).resolve_left (fun h' ↦ h (.inl h')),
        (lt_or_gt_of_ne hp').resolve_right (fun h' ↦ h (.inr h'))⟩
    exact Or.inr ⟨hh,curve_decreasing hh (hu.trans huz) hzv, curve_decreasing hh hu huz⟩

theorem curve_no_three (hp : p ≠ -1) (hp' : p ≠ 1) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (he : u ^ ((p+1)/2) = l * u - m) (hf : v ^ ((p+1)/2) = l * v - m)
    (hg : w ^ ((p+1)/2) = l * w - m) : False := by
  rcases curve_bracket hp hp' hu huv he hf with ⟨h,_,a⟩ | ⟨h,a,_⟩ <;>
    rcases curve_bracket hp hp' (hu.trans huv) hvw hf hg with ⟨h',b,_⟩ | ⟨h',_,b⟩
  · exact (a.trans b).false
  · rcases h with h | h <;> linarith
  · rcases h' with h' | h' <;> linarith
  · exact (b.trans a).false

theorem multiplier_two_values (hp : p ≠ -1) (hp' : p ≠ 1)
    (hx : x ∈ layer n S T) (hgap : (n : ℝ)^2 < S*T)
    (he : ∀ i, x i ^ (p-1) = l - m*(x i ^ 2)⁻¹) :
    ∃ i j, x i < x j ∧ (∀ k, x k = x i ∨ x k = x j) := by
  obtain ⟨a,b,hab⟩ := layer_nonconstant hx hgap
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨a,mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_min_image univ x hne
  obtain ⟨j, _, hj⟩ := exists_max_image univ x hne
  have hij : x i < x j := by
    by_contra! h
    have eq (k : Fin n) : x k = x i := le_antisymm ((hj k (mem_univ _)).trans h)
      (hi k (mem_univ _))
    exact hab ((eq a).trans (eq b).symm)
  refine ⟨i,j,hij,fun k ↦ ?_⟩
  by_contra! hk
  have hik := lt_of_le_of_ne (hi k (mem_univ _)) (Ne.symm hk.1)
  have hkj := lt_of_le_of_ne (hj k (mem_univ _)) hk.2
  exact curve_no_three hp hp' (sq_pos_of_pos (hx.1 i))
    ((sq_lt_sq₀ (hx.1 i).le (hx.1 k).le).mpr hik) ((sq_lt_sq₀ (hx.1 k).le (hx.1 j).le).mpr hkj)
    (curve_equation (hx.1 i) (he i)) (curve_equation (hx.1 k) (he k))
      (curve_equation (hx.1 j) (he j))

theorem layer_extremal_two_values (hp : p ≠ -1) (hp' : p ≠ 1)
    (hx : x ∈ layer n S T) (hgap : (n : ℝ)^2 < S*T)
    (he : IsExtrOn (objective p) (layer n S T) x) :
    ∃ i j, x i < x j ∧ (∀ k, x k = x i ∨ x k = x j) := by
  obtain ⟨_,_,h⟩ := layer_multiplier hx hgap he
  exact multiplier_two_values hp hp' hx hgap h

end Ratio132
