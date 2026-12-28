import Statement132
noncomputable section
namespace Ratio132
open Real
theorem gamma_gt_one {a : ℝ} (ha : 0 < a) (hb : a < 1) : 1 < gamma a := by
  have h : 1 < 2-a := by linarith
  rw [gamma, lt_div_iff₀ (log_pos h), one_mul]
  apply log_lt_log (by linarith)
  rw [lt_div_iff₀ ha]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]

theorem compare_gamma {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (2 < gamma a ↔ a*(2-a)^2 < 1) ∧ (gamma a < 2 ↔ 1 < a*(2-a)^2) := by
  have h : 1 < 2-a := by linarith
  have ha' : 0 < 1/a := by positivity
  have he : 2*log (2-a) = log ((2-a)^2) := by rw [log_pow]; norm_num
  have hh : 0 < (2-a)^2 := pow_pos (by linarith) _
  rw [gamma, lt_div_iff₀ (log_pos h), div_lt_iff₀ (log_pos h), he,
    log_lt_log_iff hh ha', log_lt_log_iff ha' hh, lt_div_iff₀ ha, div_lt_iff₀ ha, mul_comm a]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem thresholds {n : ℕ} (hn : 3 ≤ n) :
    let c := 1 / (n : ℝ)
    let d := 1 - c
    1 < gamma d ∧ gamma d < 2 ∧ 2 < gamma c := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  let c := 1 / (n:ℝ)
  have hc : 0 < c := one_div_pos.mpr (by linarith)
  have h : c ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hn'
  have hb : c < 1 := by linarith
  have hd := sub_pos.mpr hb
  have hd' : 1-c < 1 := by linarith
  refine ⟨gamma_gt_one hd hd', (compare_gamma hd hd').2.mpr ?_,
    (compare_gamma hc hb).1.mpr ?_⟩
  · change 1 < (1-c)*(2-(1-c))^2
    have h1 : 0 < 1-c-c^2 := by nlinarith
    nlinarith [mul_pos hc h1]
  · have h1 : 0 < c^2-3*c+1 := by nlinarith [sq_pos_of_pos hc]
    nlinarith [mul_pos hd h1]

theorem log_tail {a p : ℝ} (ha : 0 < a) (hb : a < 1) (hp : 0 < p) :
    log ((2-a)*a^(1/p)) = (p-gamma a)*log (2-a)/p := by
  have h : 1 < 2-a := by linarith
  have hh := (log_pos h).ne'
  rw [log_mul (by linarith) (rpow_pos_of_pos ha _).ne', log_rpow ha, gamma,
    one_div a, log_inv]
  field_simp
  ring
end Ratio132
