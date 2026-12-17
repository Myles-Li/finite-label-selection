import FiniteLabels.PeakBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

open Set
noncomputable section
namespace FiniteLabels.Peak
variable {n : ℕ} {a b c w x : ℝ}

def K (n : ℕ) : ℝ := (n:ℝ)+1
def sec (n : ℕ) (a b : ℝ) := (b^(n+1)-a^(n+1))/(b-a)
def err (n : ℕ) (a b x : ℝ) := a^(n+1)+(x-a)*sec n a b-x^(n+1)

lemma Kpos (n) : 0 < K n := by unfold K;positivity
lemma strict (hn : 1 ≤ n) : StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x^(n+1)) :=
  strictConvexOn_pow (by omega)

lemma pow_der (n : ℕ) (a : ℝ) : HasDerivAt (fun x => x^(n+1)) (K n * a^n) a := by
  refine ((hasDerivAt_id' a).pow (n+1)).congr_deriv ?_
  simp [K]

lemma tangent_strict (hn : 1 ≤ n) (hw : 0 ≤ w) (hx : 0 ≤ x) (hne : x ≠ w) :
    w^(n+1)+(x-w)*(K n*w^n) < x^(n+1) := by
  have d := pow_der n w
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := (strict hn).slope_lt_deriv hx hw h d.differentiableAt
    rw [d.deriv,slope_def_field] at hh
    have := (div_lt_iff₀ (sub_pos.mpr h)).mp hh
    linarith
  · have hh := (strict hn).deriv_lt_slope hw hx h d.differentiableAt
    rw [d.deriv,slope_def_field] at hh
    have := (lt_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith

structure Crest (n : ℕ) (a b w : ℝ) : Prop where
  left : 0 < a
  lo : a < w
  hi : w < b
  slope : sec n a b = K n*w^n
  peak : a^(n+1)+(w-a)*(K n*w^n)-w^(n+1) = 1

/-- At every strictly positive left endpoint there is a right end
whose power chord has exactly unit maximum overshoot. -/
lemma next_crest (hn : 1 ≤ n) (ha : 0 < a) : ∃ b w, Crest n a b w := by
  let f (x : ℝ) := a^(n+1)+(x-a)*(K n*x^n)-x^(n+1)
  let y := K n*a+2
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy : a < y := by unfold y K;nlinarith
  have hy1 : 1 ≤ y := by unfold y K;nlinarith
  have he : 1 ≤ f y := by
    have e : f y = a^(n+1)+(n*y-K n*a)*y^n := by unfold f K;rw [pow_succ y];ring
    have e' : 1 ≤ n*y-K n*a := by
      have hy' : y = K n*a+2 := rfl
      nlinarith
    rw [e]
    exact le_add_of_nonneg_of_le (pow_nonneg ha.le _) (one_le_mul_of_one_le_of_one_le e' (one_le_pow₀ hy1))
  have fa : f a = 0 := by simp [f]
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hy.le
    (show Continuous f by unfold f;fun_prop).continuousOn (show 1 ∈ Icc (f a) (f y) from
      ⟨by rw [fa];norm_num,he⟩)
  have haw : a < w := lt_of_le_of_ne hw.1 fun e => by rw [← e,fa] at hw';norm_num at hw'
  let s := K n*w^n
  have hw0 := ha.trans haw
  have hs : 0 < s := mul_pos (Kpos _) (pow_pos hw0 _)
  let g (x : ℝ) := x^(n+1)-a^(n+1)-(x-a)*s
  let z := s+w+a^(n+1)+1
  have ha' := pow_pos ha (n+1)
  have hz : w < z := by unfold z;linarith
  have hz1 : 1 ≤ z := by unfold z;linarith
  have hz2 : a^(n+1)+s ≤ z := by unfold z;linarith
  have hv : z ≤ z^n := by simpa using pow_le_pow_right₀ hz1 hn
  have hg : 0 ≤ g z := by
    unfold g
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (hz2.trans hv) (show 0 ≤ z by linarith)]
  have gw : g w = -1 := by unfold g s;unfold f at hw';linarith
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc hz.le
    (show Continuous g by unfold g;fun_prop).continuousOn (show 0 ∈ Icc (g w) (g z) from
      ⟨by rw [gw];norm_num,hg⟩)
  have hwb : w < b := lt_of_le_of_ne hb.1 fun e => by rw [← e,gw] at hb';norm_num at hb'
  refine ⟨b,w,ha,haw,hwb,?_,hw'⟩
  rw [sec,div_eq_iff (sub_pos.mpr (haw.trans hwb)).ne']
  unfold g s at hb'
  linarith

lemma Crest.exact (h : Crest n a b w) : err n a b w = 1 := by
  rw [err,h.slope,h.peak]

lemma Crest.off (h : Crest n a b w) (hn : 1 ≤ n) (hx : 0 ≤ x) (hxw : x ≠ w) :
    err n a b x < 1 := by
  rw [err,h.slope]
  linarith [h.peak,tangent_strict hn (h.left.trans h.lo).le hx hxw]

lemma Crest.upper (h : Crest n a b w) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    err n a b x ≤ 1 := by
  rcases eq_or_ne x w with rfl|he
  · exact h.exact.le
  · exact (h.off hn hx he).le

lemma Crest.first_point (h : Crest n 1 b w) : w = 1+(n:ℝ)⁻¹ := by
  have hh := h.peak
  rw [one_pow,pow_succ] at hh
  unfold K at hh
  have he : ((n:ℝ)*w-((n:ℝ)+1))*w^n = 0 := by linarith
  have hg := (mul_eq_zero.mp he).resolve_right (pow_pos (h.left.trans h.lo) _).ne'
  have hn : (n:ℝ) ≠ 0 := by intro hz;rw [hz] at hg;norm_num at hg
  field_simp
  linarith
