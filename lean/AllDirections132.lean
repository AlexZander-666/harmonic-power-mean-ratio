import Sharp132
import Center132
import LayerRecovery132
import FaceLimit132
noncomputable section
namespace Ratio132
open Filter Set Topology
variable {n : ℕ} {p S T : ℝ}
def level (x : Fin n → ℝ) := (∑ i, x i) * (∑ i, (x i)⁻¹)/(n:ℝ)^2

theorem level_repr {x : Fin n → ℝ} (hx : x ∈ layer n S T) (hv : valid p x)
    (h : ∃ i j, x i < x j ∧ (∀ k, x k = x i ∨ x k = x j)) :
    ∃ k ∈ Ioo 0 n, value p x = ratio ((k:ℝ)/n) p (layerRoot ((k:ℝ)/n) (S*T/(n:ℝ)^2)) := by
  obtain ⟨i,j,hij,ha⟩ := h
  obtain ⟨hk,hkn,ht,hf⟩ := form_of_two_levels (hx.1 i) hij ha hv.2.1
  have he := (form_two_recovery p hk hkn ht hf).2.1
  rw [hx.2.1,hx.2.2] at he
  exact ⟨_,⟨hk,hkn⟩,(form_two_value hk hkn ht hf hv).trans (congrArg _ he)⟩

theorem center_limit {α : Type*} {l : Filter α} {x : α → Fin n → ℝ}
    (hn : 3 ≤ n) (hp : p ≠ -1)
    (h : ∀ᶠ j in l, (∀ i, 0 < x j i) ∧ ∃ i k, x j i ≠ x j k)
    (hl : Tendsto (fun j => level (x j)) l (𝓝 1)) :
    Tendsto (fun j => value p (x j)) l (𝓝 (2/(p+1))) := by
  have hn' : 0 < n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  by_cases he : p = 1
  · subst p
    have e : (2:ℝ)/(1+1) = 1 := by norm_num
    rw [e]
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with j hj
    have hy := layer_self hj.1
    exact (one_value (layer_valid hn' hp (strict_layer_gap hy hj.2).2 hy)).symm
  have hl' : Tendsto (fun j => level (x j)) l (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl,?_⟩
    filter_upwards [h] with j hj
    exact (one_lt_div (sq_pos_of_pos hn0)).mpr (strict_layer_gap (layer_self hj.1) hj.2).2
  let f (k : ℕ) (j : α) := ratio ((k:ℝ)/n) p (layerRoot ((k:ℝ)/n) (level (x j)))
  have lim (k : ℕ) (hk : k ∈ Ioo 0 n) : Tendsto (f k) l (𝓝 (2/(p+1))) := by
    obtain ⟨ha,hb⟩ := two_fraction hk.1 hk.2
    have ht : Tendsto (layerRoot ((k:ℝ)/n)) (𝓝[>] 1) (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨layerRoot_tendsto_one _,?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (layerRoot_spec ha hb hu).1
    exact (ratio_center ha hb hp).comp (ht.comp hl')
  rw [tendsto_order]
  constructor
  · intro a ha
    have ev : ∀ᶠ j in l, ∀ k ∈ Ioo 0 n, a < f k j :=
      (eventually_all_finite (finite_Ioo 0 n)).mpr fun k hk => (lim k hk).eventually (lt_mem_nhds ha)
    filter_upwards [ev,h] with j hj hx
    have hy := layer_self hx.1
    obtain ⟨u,hu,_,_,hv,_,ht,_,hb⟩ := layer_value_two_ends hn' hp he hy hx.2
    obtain ⟨k,hk,eq⟩ := level_repr hu hv ht
    exact (hj k hk).trans_le (eq.ge.trans (hb _ hy).1)
  · intro a ha
    have ev : ∀ᶠ j in l, ∀ k ∈ Ioo 0 n, f k j < a :=
      (eventually_all_finite (finite_Ioo 0 n)).mpr fun k hk => (lim k hk).eventually (gt_mem_nhds ha)
    filter_upwards [ev,h] with j hj hx
    have hy := layer_self hx.1
    obtain ⟨_,_,u,hu,_,hv,_,ht,hb⟩ := layer_value_two_ends hn' hp he hy hx.2
    obtain ⟨k,hk,eq⟩ := level_repr hu hv ht
    exact ((hb _ hy).2.trans eq.le).trans_lt (hj k hk)
end Ratio132
