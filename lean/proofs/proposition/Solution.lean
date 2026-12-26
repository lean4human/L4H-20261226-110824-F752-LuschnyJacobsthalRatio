import Target
import Mathlib


private noncomputable def alpha : ℝ := (3 + Real.sqrt 41) / 2
private noncomputable def beta : ℝ := (3 - Real.sqrt 41) / 2

private theorem root_facts :
    alpha ^ 2 = 3 * alpha + 8 ∧ beta ^ 2 = 3 * beta + 8 ∧
    alpha - beta = Real.sqrt 41 ∧ alpha + beta = 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
  unfold alpha beta
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> ring

private theorem closedForm (n : ℕ) (hn : 1 ≤ n) :
    (luschnyScaled n : ℝ) = 3 / Real.sqrt 41 * (alpha ^ n - beta ^ n) := by
  obtain ⟨ha, hb, hd, hs⟩ := root_facts
  have sqrt_ne : Real.sqrt 41 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · change (3 : ℝ) = 3 / Real.sqrt 41 * (alpha ^ 1 - beta ^ 1)
      rw [pow_one, pow_one, hd]
      field_simp
    rcases n with _ | n
    · change (9 : ℝ) = 3 / Real.sqrt 41 * (alpha ^ 2 - beta ^ 2)
      have q : alpha ^ 2 - beta ^ 2 = 3 * Real.sqrt 41 := by
        calc
          alpha ^ 2 - beta ^ 2 = (alpha - beta) * (alpha + beta) := by ring
          _ = _ := by rw [hd, hs]; ring
      rw [q]
      field_simp
      norm_num
    have hrec : (luschnyScaled (n + 3) : ℝ) =
        3 * (luschnyScaled (n + 2) : ℝ) + 8 * (luschnyScaled (n + 1) : ℝ) := by
      norm_num [luschnyScaled, Nat.cast_add, Nat.cast_mul]
    rw [hrec, ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]
    have hA : alpha ^ (n + 3) = 3 * alpha ^ (n + 2) + 8 * alpha ^ (n + 1) := by
      rw [show n + 3 = n + 1 + 2 by omega, show n + 2 = n + 1 + 1 by omega,
        pow_add, pow_add, ha, pow_one]
      ring
    have hB : beta ^ (n + 3) = 3 * beta ^ (n + 2) + 8 * beta ^ (n + 1) := by
      rw [show n + 3 = n + 1 + 2 by omega, show n + 2 = n + 1 + 1 by omega,
        pow_add, pow_add, hb, pow_one]
      ring
    rw [hA, hB]
    ring

private theorem sourceLimit : wishpool_target_prop := by
  have hs : 0 < Real.sqrt 41 := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < alpha := by unfold alpha; positivity
  have hab : |beta / alpha| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha, one_mul, abs_lt]
    unfold alpha beta
    constructor <;> linarith
  have p : Filter.Tendsto (fun n : ℕ => (beta / alpha) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hab
  have p_succ : Filter.Tendsto (fun n : ℕ => (beta / alpha) ^ (n + 1)) Filter.atTop (nhds 0) :=
    p.comp (Filter.tendsto_add_atTop_nat 1)
  have hnum : Filter.Tendsto (fun n : ℕ => 1 - (beta / alpha) ^ n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub p
  have hden : Filter.Tendsto (fun n : ℕ => alpha * (1 - (beta / alpha) ^ (n + 1)))
      Filter.atTop (nhds alpha) := by
    have hc : Filter.Tendsto (fun _ : ℕ => alpha) Filter.atTop (nhds alpha) := tendsto_const_nhds
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    simpa using hc.mul (h1.sub p_succ)
  have hquot := hnum.div hden ha.ne'
  have hreal : Filter.Tendsto
      (fun n : ℕ => (luschnyScaled n : ℝ) / (luschnyScaled (n + 1) : ℝ))
      Filter.atTop (nhds (1 / alpha)) := by
    apply hquot.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    change (1 - (beta / alpha) ^ n) / (alpha * (1 - (beta / alpha) ^ (n + 1))) = _
    rw [closedForm n hn, closedForm (n + 1) (by omega), div_pow, div_pow, pow_succ alpha]
    field_simp
  have halpha : 1 / alpha = 2 / (Real.sqrt 41 + 3) := by
    unfold alpha
    field_simp
    ring
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
  refine ⟨halpha ▸ hreal, ?_⟩
  field_simp
  nlinarith


theorem wishpool_solution : wishpool_target_prop :=
  sourceLimit
