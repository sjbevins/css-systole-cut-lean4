module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Analytic Inequalities for the Systole-Cut Bound

Proves:
* `exp_sub_one_le_two_mul`: `exp y - 1 ≤ 2 y` for `0 ≤ y ≤ 5/4` via convexity of `exp`
  and `Real.exp_one_lt_d9`.
* `sharp_le_log_bound`: converts the exponential bound `m * min(1, (m+1)^(1/⌊σ/2⌋) - 1)`
  into `4 m ln(m + 1) / (σ - 1)`.
* `min_le_one_add_two_sqrt`: derives `min(a, b) ≤ 1 + 2 √c` from `a (b - 1) ≤ 4 c`.
-/

@[expose] public section
namespace CSSSystoleCut

/-- `exp y - 1 ≤ 2 y` for `0 ≤ y ≤ 5/4` (Lemma 6(a)). -/
lemma exp_sub_one_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 5 / 4) :
    Real.exp y - 1 ≤ 2 * y := by
  have he54 : Real.exp (5 / 4 : ℝ) ≤ 7 / 2 := by
    have hpow4 : (Real.exp (5 / 4 : ℝ)) ^ (4 : ℕ) ≤ (7 / 2 : ℝ) ^ (4 : ℕ) := by
      have h1 : (Real.exp (5 / 4 : ℝ)) ^ (4 : ℕ) = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1, h2]
      have hlt : Real.exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
      have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      calc (Real.exp 1) ^ (5 : ℕ)
          ≤ (2.7182818286 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ hpos hlt 5
        _ ≤ (7 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    nlinarith [Real.exp_pos (5 / 4 : ℝ),
      sq_nonneg (Real.exp (5 / 4 : ℝ)),
      sq_nonneg ((Real.exp (5 / 4 : ℝ)) ^ 2 - (7 / 2 : ℝ) ^ 2)]
  let t : ℝ := (4 / 5) * y
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (5 / 4 : ℝ)) ht1 ht0 (by ring)
  have hcomb : (1 - t) • (0 : ℝ) + t • (5 / 4 : ℝ) = y := by dsimp [t, smul_eq_mul]; ring
  rw [hcomb, Real.exp_zero] at hconv
  simp only [smul_eq_mul] at hconv
  dsimp [t] at hconv
  nlinarith

/-- Converts the sharp exponential bound into `4 m ln(m + 1)`. -/
lemma sharp_le_log_bound (m σ : ℕ) (hσ : 2 ≤ σ) :
    (m : ℝ) * min 1 (((m : ℝ) + 1) ^ (1 / ((σ / 2 : ℕ) : ℝ)) - 1) * ((σ : ℝ) - 1) ≤
      4 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  let R : ℕ := σ / 2
  have hR_pos_nat : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hσ_le : (σ : ℝ) - 1 ≤ 2 * (R : ℝ) := by
    have : σ - 1 ≤ 2 * R := by omega
    have hcast : ((σ - 1 : ℕ) : ℝ) ≤ (2 * R : ℕ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ σ)] at hcast
    simpa using hcast
  have hσ_sub_pos : (0 : ℝ) ≤ (σ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast (by omega : 1 ≤ σ)
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  let lam : ℝ := Real.log ((m : ℝ) + 1) / (R : ℝ)
  have hlam_nonneg : 0 ≤ lam := div_nonneg hlog_nonneg (le_of_lt hR_pos)
  by_cases hcase : lam ≤ 5 / 4
  · have hpow_eq : ((m : ℝ) + 1) ^ (1 / (R : ℝ)) = Real.exp lam := by
      rw [Real.rpow_def_of_pos hm1_pos]
      congr 1; dsimp [lam]; ring
    have heps_le : ((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1 ≤ 2 * lam := by
      rw [hpow_eq]; exact exp_sub_one_le_two_mul hlam_nonneg hcase
    have hmin_le : min 1 (((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1) ≤ 2 * lam :=
      (min_le_right _ _).trans heps_le
    calc (m : ℝ) * min 1 (((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1) * ((σ : ℝ) - 1)
        ≤ (m : ℝ) * (2 * lam) * (2 * (R : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hmin_le hm_nonneg
          · exact hσ_le
          · exact hσ_sub_pos
          · positivity
      _ = 4 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
          dsimp [lam]; field_simp [ne_of_gt hR_pos]; ring
  · push Not at hcase
    have hmin_le : min 1 (((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1) ≤ 1 := min_le_left _ _
    have hR_lt : (R : ℝ) < (4 / 5) * Real.log ((m : ℝ) + 1) := by
      dsimp [lam] at hcase
      have := (lt_div_iff₀ hR_pos).mp hcase
      linarith
    calc (m : ℝ) * min 1 (((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1) * ((σ : ℝ) - 1)
        ≤ (m : ℝ) * 1 * (2 * (R : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hmin_le hm_nonneg
          · exact hσ_le
          · exact hσ_sub_pos
          · positivity
      _ = 2 * (m : ℝ) * (R : ℝ) := by ring
      _ ≤ 2 * (m : ℝ) * ((4 / 5) * Real.log ((m : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left (le_of_lt hR_lt) (by positivity)
      _ ≤ 4 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by nlinarith

/-- Derives `min(a, b) ≤ 1 + 2 √c` from `a (b - 1) ≤ 4 c` and `c ≥ 0`. -/
lemma min_le_one_add_two_sqrt {a b c : ℝ} (hc : 0 ≤ c) (h : a * (b - 1) ≤ 4 * c) :
    min a b ≤ 1 + 2 * Real.sqrt c := by
  by_cases hμ : min a b ≤ 1
  · linarith [Real.sqrt_nonneg c]
  · push Not at hμ
    have ha : min a b ≤ a := min_le_left _ _
    have hb : min a b ≤ b := min_le_right _ _
    have hsq : (min a b - 1) ^ 2 ≤ (2 * Real.sqrt c) ^ 2 := by
      calc (min a b - 1) ^ 2
          = (min a b - 1) * (min a b - 1) := sq _
        _ ≤ a * (b - 1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ ≤ 4 * c := h
        _ = (2 * Real.sqrt c) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]; norm_num
    have hsqrt_nn : 0 ≤ 2 * Real.sqrt c := by positivity
    nlinarith

end CSSSystoleCut
end
