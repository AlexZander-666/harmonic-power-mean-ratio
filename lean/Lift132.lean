import BoundaryLimit132
import WTurn132
import Sandwich132
import TwoValue132
import ZeroFace132
noncomputable section
namespace Ratio132
open Filter Topology Set
variable {n k : ℕ} {a p : ℝ}

theorem regular_of_count (hk : 0 < k) (hkn : k < n) (hp : p ≠ -1) :
    RegularProfile ((k:ℝ)/n) p := by
  intro t ht
  obtain ⟨x,hf,hx,hne⟩ := exists_form_two hk hkn ht
  have h := layer_self hx
  exact (form_two_valid_iff p hk hkn ht hf).mp
    (layer_valid (hk.trans hkn) hp (strict_layer_gap h hne).2 h)

/-- The multiplicity conclusion required at each positive layer extremum. -/
def MaxCount (n : ℕ) (p : ℝ) (k : ℕ) : Prop :=
  ∀ {S T : ℝ} {x : Fin n → ℝ}, x ∈ layer n S T → (n:ℝ)^2 < S*T →
    IsMaxOn (objective p) (layer n S T) x → ∃ t > 1, form k 1 t x

def MinCount (n : ℕ) (p : ℝ) (k : ℕ) : Prop :=
  ∀ {S T : ℝ} {x : Fin n → ℝ}, x ∈ layer n S T → (n:ℝ)^2 < S*T →
    IsMinOn (objective p) (layer n S T) x → ∃ t > 1, form k 1 t x

theorem lift_low (hk : 0 < k) (hkn : k < n) (hp : p ≠ -1) (hm : MaxCount n p k)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hnc : ∃ i j, x i ≠ x j) :
    ∃ t > 1, ratio ((k:ℝ)/n) p t ≤ value p x ∧
      (ratio ((k:ℝ)/n) p t = value p x → form k 1 t x) := by
  have hl := layer_self hx
  obtain ⟨hT,hg⟩ := strict_layer_gap hl hnc
  have hn := hk.trans hkn
  by_cases h : IsMaxOn (objective p) (layer n (∑ i, x i) (∑ i, (x i)⁻¹)) x
  · obtain ⟨t,ht,hf⟩ := hm hl hg h
    have he := form_two_value hk hkn ht hf (layer_valid hn hp hg hl)
    exact ⟨t,ht,he.ge,fun _ => hf⟩
  obtain ⟨y,hy,hymax⟩ := (layer_extrema p hT hl).2
  obtain ⟨t,ht,hf⟩ := hm hy hg hymax
  have he := form_two_value hk hkn ht hf (layer_valid hn hp hg hy)
  refine ⟨t,ht,he.ge.trans ((layer_value_iff hn hT hg hy hl hp).mpr
    ((objective_le_iff_pm_le hn hx hy.1).mp (hymax hl))), ?_⟩
  intro eq
  have hh := (layer_value_iff hn hT hg hl hy hp).mp (eq.ge.trans he.ge)
  have ho := (objective_le_iff_pm_le hn hy.1 hx).mpr hh
  exact (h (isMaxOn_iff.mpr fun _ hz => (hymax hz).trans ho)).elim

theorem lift_high (hk : 0 < k) (hkn : k < n) (hp : p ≠ -1) (hm : MinCount n p k)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hnc : ∃ i j, x i ≠ x j) :
    ∃ t > 1, value p x ≤ ratio ((k:ℝ)/n) p t ∧
      (ratio ((k:ℝ)/n) p t = value p x → form k 1 t x) := by
  have hl := layer_self hx
  obtain ⟨hT,hg⟩ := strict_layer_gap hl hnc
  have hn := hk.trans hkn
  by_cases h : IsMinOn (objective p) (layer n (∑ i, x i) (∑ i, (x i)⁻¹)) x
  · obtain ⟨t,ht,hf⟩ := hm hl hg h
    have he := form_two_value hk hkn ht hf (layer_valid hn hp hg hl)
    exact ⟨t,ht,he.le,fun _ => hf⟩
  obtain ⟨y,hy,hymax⟩ := (layer_extrema p hT hl).1
  obtain ⟨t,ht,hf⟩ := hm hy hg hymax
  have he := form_two_value hk hkn ht hf (layer_valid hn hp hg hy)
  refine ⟨t,ht,((layer_value_iff hn hT hg hl hy hp).mpr
    ((objective_le_iff_pm_le hn hy.1 hx).mp (hymax hl))).trans he.le, ?_⟩
  intro eq
  have hh := (layer_value_iff hn hT hg hy hl hp).mp (he.le.trans eq.le)
  have ho := (objective_le_iff_pm_le hn hx hy.1).mpr hh
  exact (h (isMinOn_iff.mpr fun _ hz => ho.trans (hymax hz))).elim
end Ratio132
