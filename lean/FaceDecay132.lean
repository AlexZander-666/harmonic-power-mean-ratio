import Sandwich132

/-! Estimates and filter limits for simultaneous, arbitrarily unequal decay of coordinates. -/
noncomputable section
namespace Ratio132
open Filter Finset
open scoped Topology
variable {n : ℕ} {S p : ℝ} {x : Fin n → ℝ}

theorem hm_eq_pos_coords (hn : 0 < n) (hx : ∀ i, 0 < x i) :
    hm x = n / (∑ i, (x i)⁻¹) ∧ 0 < ∑ i, (x i)⁻¹ := by
  have hne : ¬∃ i, x i = 0 := fun ⟨i,hi⟩ ↦ (hx i).ne' hi
  exact ⟨if_neg hne,sum_pos (fun i _ ↦ inv_pos.mpr (hx i)) ⟨⟨0,hn⟩,mem_univ _⟩⟩

theorem exists_coord_le_hm (hn : 0 < n) (hx : ∀ i, 0 < x i) :
    ∃ i, x i ≤ hm x := by
  obtain ⟨he,hT⟩ := hm_eq_pos_coords hn hx
  have hh : 0 < hm x := by rw [he]; positivity
  by_contra! h
  have hlt : (∑ i, (x i)⁻¹) < ∑ _i : Fin n, (hm x)⁻¹ :=
    sum_lt_sum_of_nonempty ⟨⟨0,hn⟩,mem_univ _⟩ fun i _ ↦ (inv_lt_inv₀ (hx i) hh).mpr (h i)
  have hn' : 0 < (n : ℝ) := by positivity
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,inv_div,mul_div_cancel₀ _ hn'.ne']
    at hlt
  exact hlt.false

theorem neg_pm_by_hm (hn : 0 < n) (hp : p < 0) (hx : ∀ i, 0 < x i) :
    0 ≤ pm p x ∧ pm p x ≤ hm x / (n : ℝ) ^ (1/p) := by
  obtain ⟨i,hi⟩ := exists_coord_le_hm hn hx
  have hn' : 0 < (n : ℝ) := by positivity
  have hxi := Real.rpow_pos_of_pos (hx i) p
  have hle : x i ^ p / (n : ℝ) ≤ (∑ j, x j ^ p) / (n : ℝ) :=
    div_le_div_of_nonneg_right
      (single_le_sum (f := fun j ↦ x j ^ p)
        (fun j _ ↦ Real.rpow_nonneg (hx j).le p) (mem_univ i)) hn'.le
  rw [pm, if_neg hp.ne]
  refine ⟨Real.rpow_nonneg ((div_pos hxi hn').le.trans hle) _,?_⟩
  refine (Real.rpow_le_rpow_of_nonpos (div_pos hxi hn') hle (one_div_neg.mpr hp).le).trans ?_
  rw [Real.div_rpow hxi.le hn'.le, ← Real.rpow_mul (hx i).le, mul_one_div_cancel hp.ne,
    Real.rpow_one]
  exact div_le_div_of_nonneg_right hi (Real.rpow_nonneg hn'.le _)

theorem geom_product_by_hm (hn : 0 < n) (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = S) :
    0 ≤ ∏ i, x i ∧ ∏ i, x i ≤ hm x * S^(n-1) := by
  obtain ⟨i,hi⟩ := exists_coord_le_hm hn hx
  have hc (j : Fin n) : x j ≤ S := by
    rw [← hs]
    exact single_le_sum (f := x) (fun k _ ↦ (hx k).le) (mem_univ j)
  have hb : ∏ j ∈ univ.erase i, x j ≤ S^(n-1) := by
    have hh := prod_le_prod (s := univ.erase i) (f := x) (g := fun _ ↦ S)
      (fun j _ ↦ (hx j).le) (fun j _ ↦ hc j)
    simpa only [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] using hh
  refine ⟨prod_nonneg (fun j _ ↦ (hx j).le),?_⟩
  rw [← mul_prod_erase univ x (mem_univ i)]
  exact mul_le_mul hi hb (prod_nonneg (fun j _ ↦ (hx j).le)) ((hx i).le.trans hi)

variable {α : Type*} {L : Filter α} {X : α → Fin n → ℝ}

theorem pm_tendsto_zero_neg (hn : 0 < n) (hp : p < 0)
    (hx : ∀ᶠ t in L, ∀ i, 0 < X t i) (hh : Tendsto (fun t ↦ hm (X t)) L (𝓝 0)) :
    Tendsto (fun t ↦ pm p (X t)) L (𝓝 0) := by
  have h := hx.mono fun _ ht ↦ neg_pm_by_hm hn hp ht
  exact squeeze_zero' (h.mono fun _ ht ↦ ht.1) (h.mono fun _ ht ↦ ht.2)
    (by simpa using hh.div_const ((n : ℝ)^(1/p)))

theorem pm_tendsto_zero_geom (hn : 0 < n)
    (hx : ∀ᶠ t in L, ∀ i, 0 < X t i) (hs : ∀ᶠ t in L, ∑ i, X t i = S)
    (hh : Tendsto (fun t ↦ hm (X t)) L (𝓝 0)) :
    Tendsto (fun t ↦ pm 0 (X t)) L (𝓝 0) := by
  have h := (hx.and hs).mono fun _ ht ↦ geom_product_by_hm hn ht.1 ht.2
  have ht : Tendsto (fun t ↦ ∏ i, X t i) L (𝓝 0) :=
    squeeze_zero' (h.mono fun _ hc ↦ hc.1) (h.mono fun _ hc ↦ hc.2)
      (by simpa using hh.mul_const (S^(n-1)))
  have hn' : 0 < 1/(n : ℝ) := by positivity
  simpa only [pm, ↓reduceIte, Real.zero_rpow hn'.ne'] using ht.rpow_const (Or.inr hn'.le)

theorem pm_tendsto_zero_nonpos (hn : 0 < n) (hp : p ≤ 0)
    (hx : ∀ᶠ t in L, ∀ i, 0 < X t i) (hs : ∀ᶠ t in L, ∑ i, X t i = S)
    (hh : Tendsto (fun t ↦ hm (X t)) L (𝓝 0)) :
    Tendsto (fun t ↦ pm p (X t)) L (𝓝 0) := by
  rcases hp.eq_or_lt with rfl | hp'
  · exact pm_tendsto_zero_geom hn hx hs hh
  · exact pm_tendsto_zero_neg hn hp' hx hh

end Ratio132
