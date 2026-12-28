import EdgeLift132
import Infinite132
import WCount132
noncomputable section
namespace Ratio132

def Counts (n : ℕ) (p : ℝ) : Prop :=
  ((p < -1 ∨ 1 < p) → MaxCount n p 1 ∧ MinCount n p (n-1)) ∧
  ((-1 < p ∧ p < 1) → MaxCount n p (n-1) ∧ MinCount n p 1)

theorem classification {n : ℕ} (hn : 3 ≤ n) (p : ℝ) (h : Counts n p) : Sharp132 n p := by
  let c := 1/(n:ℝ)
  let d := 1-c
  have hc : c = ((1:ℕ):ℝ)/n := by simp [c]
  have hd : d = ((n-1:ℕ):ℝ)/n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn'.ne']
  have hk : 0 < n-1 := by omega
  have hkn : n-1 < n := by omega
  have hn1 : 1 < n := by omega
  have hreg (hne : p ≠ -1) : RegularProfile c p := hc.symm ▸ regular_of_count Nat.one_pos hn1 hne
  obtain ⟨h1,h2,h3⟩ := thresholds hn
  obtain ⟨w1,w2,w3,w4,w5⟩ := W_profile_cases hn p
  have lo (hp : 1 < p) (hw : ∀ t > 1, W c p t < 1) :
      lower n p (edge c p) (form 1 0 1) := by
    have hpos := zero_lt_one.trans hp
    refine sharp_edge_low Nat.one_pos hn1 hc hpos (h.1 (.inr hp)).1 hw
      (fun _ hf => form_c_edge hn hpos hf) ?_
    intro x hx hz
    have e := zero_face_c hn hpos hp.ne' hx hz
    exact ⟨e.1 hp,e.2.2⟩
  have hi (hp : 1 < p) (hw : ∀ t > 1, 1 < W d p t) :
      upper n p (edge d p) (form (n-1) 0 1) := by
    have hpos := zero_lt_one.trans hp
    refine sharp_edge_high hk hkn hd hpos (h.1 (.inr hp)).2 hw
      (fun _ hf => form_d_edge hn hpos hf) ?_
    intro x hx hz
    have e := zero_face_d hn hpos hp.ne' hx hz
    exact ⟨e.1 hp,e.2.2⟩
  have dl (hp : -1 < p) (hp' : p < 1) :
      ∃ t, onlyRoot d p t ∧ lower n p (inside d p t) (form (n-1) 1 t) := by
    apply inner_low hk hkn hd hp.ne' (h.2 ⟨hp,hp'⟩).1 (w2 hp hp').2
    exact fun _ hx hpos hz => (zero_face_d hn hpos hp'.ne hx hz).2.1 hp'
  have du (hp : p < -1 ∨ 1 < p) (hw : WDown d p) :
      ∃ t, onlyRoot d p t ∧ upper n p (inside d p t) (form (n-1) 1 t) := by
    apply inner_high hk hkn hd (by rcases hp with hp|hp <;> linarith) (h.1 hp).2 hw
    intro x hx hpos hz
    have hpp : 1 < p := hp.resolve_left (by linarith)
    exact (zero_face_d hn hpos hpp.ne' hx hz).1 hpp
  refine ⟨⟨h1,h2,h3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    exact ⟨values_not_bddBelow hn hp (hreg hp.ne), du (.inl hp) (w1 hp).2⟩
  · rintro rfl
    exact neg_one_empty n
  · rintro ⟨hp,hp'⟩
    exact ⟨dl hp (hp'.trans_lt zero_lt_one), values_not_bddAbove hn hp hp' (hreg hp.ne')⟩
  · rintro ⟨hp,hp'⟩
    have hn' : -1 < p := by linarith
    refine ⟨dl hn' hp', sharp_edge_high Nat.one_pos hn1 hc hp (h.2 ⟨hn',hp'⟩).2
      (w2 hn' hp').1 (fun _ hf => form_c_edge hn hp hf) ?_⟩
    intro x hx hz
    have e := zero_face_c hn hp hp'.ne hx hz
    exact ⟨e.2.1 hp',e.2.2⟩
  · rintro rfl
    exact one_values hn
  · rintro ⟨hp,hp'⟩
    exact ⟨lo hp (w3 hp hp').1, du (.inr hp) (w3 hp hp').2⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨lo (h1.trans_le hp) (w4 hp hp').1, hi (h1.trans_le hp) (w4 hp hp').2⟩
  · intro hp
    have hpp : 1 < p := lt_trans (by norm_num : (1:ℝ)<2) (h3.trans hp)
    refine ⟨inner_low Nat.one_pos hn1 hc (by linarith) (h.1 (.inr hpp)).1 (w5 hp).1 ?_,
      hi hpp (w5 hp).2⟩
    exact fun _ hx hpos hz => (zero_face_c hn hpos hpp.ne' hx hz).1 hpp
end Ratio132
