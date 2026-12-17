import FiniteLabels.TwoLabels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace FiniteLabels.Peak

/-- The small cases and the exponential bound avoid a limiting argument
about the monotonicity of (1+1/n)^(n+1). -/
lemma first_estimate {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (he : y = 1+(n:ℝ)⁻¹) :
    (y^n-1)*(y^(n+1)-139/100) < 14/5 := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have h1 : 1 ≤ y := by rw [he];simp
  have h2 : 1 ≤ y^n := one_le_pow₀ h1
  by_cases h : 10 ≤ n
  · have ha : y^n ≤ 2.72 := by
      rw [he]
      exact Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hb : y ≤ 1.1 := by
      rw [he,← one_div]
      have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10)
        (by exact_mod_cast h : (10:ℝ) ≤ n)
      linarith
    have hc : y^(n+1) ≤ 2.72*1.1 := by
      rw [pow_succ]
      exact mul_le_mul ha hb (by linarith) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hc)]
  · have h' : n ≤ 9 := by omega
    rw [he]
    interval_cases n <;> norm_num

/-- A polynomial substitute for the second-derivative estimate in Section 6.9. -/
lemma powers (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    2*(t^n-1) ≤ (n:ℝ)*(t-1)*(t^n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have ha := one_le_pow₀ (n := n) ht
    have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (t-1))
    have hc := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)
    nlinarith [mul_nonneg hb (show 0 ≤ t^n by linarith),
      mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t^n by linarith)]

lemma last_aux {n : ℕ} {t B : ℝ} (ht : 1 ≤ t) (hB : 0 < B) (hB9 : B ≤ 9)
    (he : 1 = B*(n*(t-1)*t^n - (t^n-1))) :
    B*(t^n-1) < 5 := by
  have ht1 := one_le_pow₀ (n := n) ht
  have e := mul_le_mul_of_nonneg_right (powers t ht n)
    (show 0 ≤ B^2*t^n from mul_nonneg (sq_nonneg _) (by linarith))
  have he' := congrArg (fun x => x*(B*(t^n+1))) he
  have h : (B*(t^n-1))^2 ≤ B*(t^n-1)+2*B := by
    linarith only [he',e]
  by_contra! hg
  nlinarith

lemma last_estimate {n : ℕ} {b z : ℝ} (hb : 0 < b) (hbz : b ≤ z) (hB : b^(n+1) ≤ 9)
    (height : b^(n+1) + (n+1:ℝ)*z^n*(z-b)-z^(n+1)=1) :
    b*(z^n-b^n) < 5 := by
  let t := z/b
  have ht : 1 ≤ t := (one_le_div hb).mpr hbz
  have he : 1 = b^(n+1)*(n*(t-1)*t^n - (t^n-1)) := by
    conv_lhs => rw [← height]
    unfold t
    rw [div_pow,pow_succ,pow_succ]
    field_simp
    ring
  have h := last_aux ht (pow_pos hb _) hB he
  have hh : b*(z^n-b^n) = b^(n+1)*(t^n-1) := by
    unfold t
    rw [div_pow,pow_succ]
    field_simp
  exact hh.trans_lt h
