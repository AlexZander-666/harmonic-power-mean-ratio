import TwoValue132
import Mathlib.Tactic.FunProp

/-! Unique layer parameter for each fixed high-coordinate count, and simultaneous recovery of sums. -/
noncomputable section
open Real Filter Topology Set Finset
namespace Ratio132

variable {a L t : ℝ} {k n : ℕ} {x : Fin n → ℝ}

/-- The ratio of arithmetic and harmonic means on the two-level profile. -/
def layerProfile (a t : ℝ) : ℝ := 1 + a * (1-a) * (t-1)^2 / t

/-- The root with t > 1 when L > 1, extended to the central layer by continuity. -/
def layerRoot (a L : ℝ) : ℝ :=
  let w := (L-1) / (a * (1-a))
  1 + (w + √(w^2 + 4*w)) / 2

/-- No second parameter larger than one can give the same layer. -/
theorem layerProfile_strictMono (ha : 0 < a) (hb : a < 1) :
    StrictMonoOn (layerProfile a) (Set.Ioi 1) := by
  intro u hu v hv huv
  have hu1 : 1 < u := hu
  have hv1 : 1 < v := hv
  have hu0 := zero_lt_one.trans hu1
  have hv0 := zero_lt_one.trans hv1
  have hmul : 1 < u*v := hu1.trans (lt_mul_of_one_lt_right hu0 hv1)
  unfold layerProfile
  apply add_lt_add_right
  rw [div_lt_div_iff₀ hu0 hv0]
  have h := mul_pos (mul_pos ha (sub_pos.mpr hb))
    (mul_pos (sub_pos.mpr huv) (sub_pos.mpr hmul))
  linarith only [h]

/-- The displayed solution lies in the required open interval and solves the exact equation. -/
theorem layerRoot_spec (ha : 0 < a) (hb : a < 1) (hL : 1 < L) :
    1 < layerRoot a L ∧ layerProfile a (layerRoot a L) = L := by
  let w := (L-1)/(a*(1-a))
  have hw : 0 < w := div_pos (sub_pos.mpr hL) (mul_pos ha (sub_pos.mpr hb))
  have hs := Real.sq_sqrt (show 0 ≤ w^2 + 4*w by positivity)
  have ht : 1 < layerRoot a L := by
    change 1 < 1 + (w + √(w^2 + 4*w)) / 2
    exact lt_add_of_pos_right _ (by positivity)
  have hid : (layerRoot a L - 1)^2 = w * layerRoot a L := by
    change (1 + (w + √(w^2 + 4*w)) / 2 - 1)^2 = w * (1 + (w + √(w^2 + 4*w)) / 2)
    linarith only [hs]
  refine ⟨ht, ?_⟩
  rw [layerProfile, hid, ← mul_assoc,
    mul_div_cancel_right₀ _ (zero_lt_one.trans ht).ne']
  have hab := (mul_pos ha (sub_pos.mpr hb)).ne'
  rw [show a * (1-a) * w = L-1 from mul_div_cancel₀ _ hab]
  ring

/-- Fixed proportion and fixed layer give exactly one size ratio above one. -/
theorem existsUnique_layer_ratio (ha : 0 < a) (hb : a < 1) (hL : 1 < L) :
    ∃! t : ℝ, 1 < t ∧ 1 + a * (1-a) * (t-1)^2 / t = L := by
  obtain ⟨ht, he⟩ := layerRoot_spec ha hb hL
  refine ⟨layerRoot a L, ⟨ht, he⟩, ?_⟩
  rintro u ⟨hu, he'⟩
  exact (layerProfile_strictMono ha hb).injOn hu ht (he'.trans he.symm)

/-- The unique branch converges to one as the layer tends to the constant layer from above. -/
theorem layerRoot_tendsto_one (a : ℝ) : Tendsto (layerRoot a) (𝓝[>] 1) (𝓝 1) := by
  have hc : Continuous (layerRoot a) := by
    unfold layerRoot
    fun_prop
  have h : layerRoot a 1 = 1 := by simp [layerRoot]
  simpa only [h] using (hc.continuousAt (x := 1)).continuousWithinAt
    (s := Set.Ioi 1) |>.tendsto

/-- Recover the original normalized sum product from a prescribed coordinate shape. -/
theorem form_two_layer (hk : 0 < k) (hkn : k < n) (ht : 1 < t) (hf : form k 1 t x) :
    (∑ i, x i) * (∑ i, (x i)⁻¹) / (n : ℝ)^2 = layerProfile ((k : ℝ) / n) t := by
  obtain ⟨hpos, _⟩ := form_two_pos hk hkn ht hf
  obtain ⟨z, hz, ha, hh, _⟩ := form_two_means 1 hk hkn ht hf
  have hne : ¬∃ i, x i = 0 := fun ⟨i, hi⟩ ↦ (hpos i).ne' hi
  have ht0 := (zero_lt_one.trans ht).ne'
  calc
    _ = am x / hm x := by
      rw [am, hm, if_neg hne, div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
        sq]
    _ = A ((k : ℝ) / n) t * D ((k : ℝ) / n) t / t := by
      rw [ha, hh, mul_div_mul_left _ _ hz.ne', div_div_eq_mul_div]
    _ = _ := by
      rw [layerProfile, ← layer_eq, sub_div, div_self ht0]
      ring

/-- For arbitrary admissible sums and multiplicity, recover a representative at the exact scale. -/
theorem exists_two_on_sums (p : ℝ) (hk : 0 < k) (hkn : k < n) {S T : ℝ}
    (hS : 0 < S) (hST : (n : ℝ)^2 < S*T) :
    let a := (k : ℝ) / n
    let t := layerRoot a (S*T / (n : ℝ)^2)
    1 < t ∧ ∃ y : Fin n → ℝ, form k 1 t y ∧ (∀ i, 0 < y i) ∧ (∃ i j, y i ≠ y j) ∧
      (∑ i, y i) = S ∧ (∑ i, (y i)⁻¹) = T ∧
      pm p y = (S / (n : ℝ) / A a t) * M a p t := by
  let a := (k : ℝ) / n
  let t := layerRoot a (S*T / (n : ℝ)^2)
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hL : 1 < S*T / (n : ℝ)^2 := (one_lt_div (by positivity)).mpr hST
  obtain ⟨ha,hb⟩ := two_fraction hk hkn
  obtain ⟨ht, he⟩ := layerRoot_spec ha hb hL
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hA : 0 < A a t := add_pos (sub_pos.mpr hb) (mul_pos ha ht0)
  have hz : 0 < S / (n : ℝ) / A a t := div_pos (div_pos hS hn) hA
  obtain ⟨y, hy, hypos, hync, hyam, _, hypm⟩ := exists_scaled_two p hk hkn ht hz
  have hsum : ∑ i, y i = S := by
    rw [am, div_mul_cancel₀ _ hA.ne'] at hyam
    exact (div_left_inj' hn.ne').mp hyam
  have hrecip : ∑ i, (y i)⁻¹ = T := by
    have heq := (form_two_layer hk hkn ht hy).trans he
    rw [hsum] at heq
    exact mul_left_cancel₀ hS.ne' ((div_left_inj' (pow_ne_zero 2 hn.ne')).mp heq)
  exact ⟨ht, y, hy, hypos, hync, hsum, hrecip, hypm⟩

/-- The original sums determine a unique ratio above one, regardless of permutation. -/
theorem existsUnique_two_on_sums (hk : 0 < k) (hkn : k < n) {S T : ℝ}
    (hS : 0 < S) (hST : (n : ℝ)^2 < S*T) :
    ∃! t : ℝ, 1 < t ∧ ∃ y : Fin n → ℝ, form k 1 t y ∧
      (∑ i, y i) = S ∧ (∑ i, (y i)⁻¹) = T := by
  obtain ⟨ht, y, hy, _, _, hs, hr, _⟩ := exists_two_on_sums 1 hk hkn hS hST
  obtain ⟨ha, hb⟩ := two_fraction hk hkn
  refine ⟨_, ⟨ht, y, hy, hs, hr⟩, ?_⟩
  rintro u ⟨hu, v, hv, hvs, hvr⟩
  apply (layerProfile_strictMono ha hb).injOn hu ht
  rw [← form_two_layer hk hkn hu hv, ← form_two_layer hk hkn ht hy, hvs, hvr, hs, hr]

/-- Conversely any prescribed two-level input is at the same root and has the same scale. -/
theorem form_two_recovery (p : ℝ) (hk : 0 < k) (hkn : k < n) (ht : 1 < t)
    (hf : form k 1 t x) :
    let a := (k : ℝ) / n
    let L := (∑ i, x i) * (∑ i, (x i)⁻¹) / (n : ℝ)^2
    1 < L ∧ t = layerRoot a L ∧ pm p x = (am x / A a t) * M a p t := by
  obtain ⟨ha, hb⟩ := two_fraction hk hkn
  have ht0 := zero_lt_one.trans ht
  have hL : 1 < (∑ i, x i) * (∑ i, (x i)⁻¹) / (n : ℝ)^2 := by
    rw [form_two_layer hk hkn ht hf, layerProfile]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos ha (sub_pos.mpr hb))
      (pow_pos (sub_pos.mpr ht) 2)) ht0)
  obtain ⟨ht', he⟩ := layerRoot_spec ha hb hL
  obtain ⟨z, _, ham, _, hpm⟩ := form_two_means p hk hkn ht hf
  have hA : 0 < A ((k : ℝ) / n) t := add_pos (sub_pos.mpr hb) (mul_pos ha ht0)
  refine ⟨hL, (layerProfile_strictMono ha hb).injOn ht ht'
    ((form_two_layer hk hkn ht hf).symm.trans he.symm), ?_⟩
  rw [ham, mul_div_cancel_right₀ _ hA.ne', hpm]

end Ratio132
