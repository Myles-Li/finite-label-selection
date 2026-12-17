import FiniteLabels.Crest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Peak
variable {a b w : ℝ} {n : ℕ}

lemma convex_mid {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*f ((a+b)/2) ≤ f a + f b := by
  have h := hf.2 ha hb (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a+b)/2 = 1/2*a + 1/2*b by ring]
  linarith

lemma Crest.mid (h : Crest n a b w) (hn : 1 ≤ n) : (a+b)/2 ≤ w := by
  have hab := h.lo.trans h.hi
  have ha := h.left
  have hb := ha.trans hab
  have cp : Continuous (fun x : ℝ => x^n) := by fun_prop
  have cd : Continuous (fun x : ℝ => (a+b-x)^n) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const (μ := volume) (c := 2*((a+b)/2)^n))
    ((cp.intervalIntegrable _ _).add (cd.intervalIntegrable _ _))
    (fun t ht => by
      have he := convex_mid (convexOn_pow (𝕜 := ℝ) n) (ha.le.trans ht.1)
        (show 0 ≤ a+b-t by linarith [ht.2])
      rw [show t+(a+b-t) = a+b by ring] at he
      exact he)
  change (∫ _ : ℝ in a..b, 2*((a+b)/2)^n) ≤ (∫ x in a..b, x^n+(a+b-x)^n) at hi
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add
    (cp.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n),
    add_sub_cancel_right,add_sub_cancel_left,integral_pow] at hi
  have hd : (b^(n+1)-a^(n+1))/K n = w^n*(b-a) := by
    apply (div_eq_iff (Kpos _).ne').mpr
    have hh := (div_eq_iff (sub_pos.mpr hab).ne').mp h.slope
    linarith
  unfold K at hd
  rw [hd] at hi
  by_contra! hv
  have he := pow_lt_pow_left₀ hv (ha.trans h.lo).le (show n ≠ 0 by omega)
  nlinarith

lemma Crest.bound (h : Crest n 1 b w) (hn : 1 ≤ n) : b^(n+1) ≤ 9 := by
  have hb := h.lo.trans h.hi
  have hp : 0 < b := by linarith
  have hh := h.upper hn (x := (1+b)/2) (by positivity)
  have he : err n 1 b ((1+b)/2) = (1+b^(n+1))/2 - ((1+b)/2)^(n+1) := by
    rw [err,sec,one_pow]
    have := sub_pos.mpr hb
    field_simp
    ring
  rw [he] at hh
  have hk : 1 ≤ ((n+1:ℕ):ℝ)*(1/2) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast;linarith
  have hmid := convex_mid (convexOn_rpow hk) (a := 1) (b := b) zero_le_one hp.le
  rw [Real.rpow_natCast_mul (by positivity), Real.one_rpow, Real.rpow_natCast_mul hp.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hmid
  let y := Real.sqrt (b^(n+1))
  let u := Real.sqrt (((1+b)/2)^(n+1))
  have h1 : y^2 = b^(n+1) := Real.sq_sqrt (by positivity)
  have h2 : u^2 = ((1+b)/2)^(n+1) := Real.sq_sqrt (by positivity)
  have h3 : 2*u ≤ 1+y := hmid
  have h4 : 0 ≤ u := Real.sqrt_nonneg _
  have h5 : 4*u^2 ≤ (1+y)^2 := by nlinarith
  have h6 : y ≤ 3 := by nlinarith
  nlinarith [show 0 ≤ y from Real.sqrt_nonneg _]
