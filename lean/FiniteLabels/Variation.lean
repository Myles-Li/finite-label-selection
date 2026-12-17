import FiniteLabels.Perturbation
open Set Filter Topology
noncomputable section
namespace FiniteLabels.Peak
variable {a b c w z : ℝ} {n : ℕ}

def alpha (n : ℕ) (a b w : ℝ) := a*(w^n-a^n)*(b-w)/(b-a)
def drift (n : ℕ) (a d t : ℝ) := a - t*d*a/K n
def moving (n : ℕ) (a b d e t : ℝ) := err n (drift n a d t) (drift n b e t)

@[simp] lemma drift_zero (n : ℕ) (a d : ℝ) : drift n a d 0 = a := by simp [drift]

lemma drift_der (n : ℕ) (a d : ℝ) :
    HasDerivAt (drift n a d) (-d*a/K n) 0 := by
  refine (((((hasDerivAt_id' (0:ℝ)).mul_const d).mul_const a).div_const (K n)).const_sub a).congr_deriv ?_
  ring

lemma Crest.alpha_bounds (h : Crest n a b w) (hn : 1 ≤ n) :
    0 ≤ alpha n a b w ∧ alpha n a b w ≤ a*(w^n-a^n)/2 := by
  have hab := h.lo.trans h.hi
  have hprod := mul_nonneg h.left.le (sub_nonneg.mpr (pow_le_pow_left₀ h.left.le h.lo.le n))
  rw [alpha]
  refine ⟨div_nonneg (mul_nonneg hprod (sub_nonneg.mpr h.hi.le)) (sub_nonneg.mpr hab.le),?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hab)]
  nlinarith [h.mid hn]

lemma Crest.scale (h : Crest n a b w) :
    b*(b^n-w^n)*(w-a)/(b-a) = alpha n a b w + 1 := by
  have hs := (div_eq_iff (sub_pos.mpr (h.lo.trans h.hi)).ne').mp h.slope
  have hp := h.peak
  rw [pow_succ b,pow_succ a] at hs
  rw [pow_succ w,pow_succ a] at hp
  unfold alpha
  have := sub_pos.mpr (h.lo.trans h.hi)
  field_simp
  linear_combination (w-a)*hs + (b-a)*hp

lemma Crest.derivatives (h : Crest n a b w) (d e : ℝ) :
    ∃ s', HasDerivAt (fun t => sec n (drift n a d t) (drift n b e t)) s' 0 ∧
      HasDerivAt (fun t => moving n a b d e t w)
        (d * alpha n a b w - e * (alpha n a b w + 1)) 0 := by
  let A := drift n a d
  let B := drift n b e
  let S t := sec n (A t) (B t)
  have ha := drift_der n a d
  have hb := drift_der n b e
  have ht : DifferentiableAt ℝ S 0 :=
    (((hb.fun_pow (n+1)).fun_sub (ha.fun_pow (n+1))).fun_div (hb.fun_sub ha)
      (by simp only [drift_zero]; exact (sub_pos.mpr (h.lo.trans h.hi)).ne')).differentiableAt
  let s' := deriv S 0
  have hS : HasDerivAt S s' 0 := ht.hasDerivAt
  have hn : B 0 - A 0 ≠ 0 := by
    simp only [A,B,drift_zero]
    exact (sub_pos.mpr (h.lo.trans h.hi)).ne'
  have he : (fun t => S t * (B t - A t)) =ᶠ[𝓝 0] (fun t => B t^(n+1)-A t^(n+1)) := by
    have hc : ContinuousAt (fun t => B t - A t) 0 := hb.continuousAt.sub ha.continuousAt
    filter_upwards [hc.eventually_ne hn] with t hne
    exact div_mul_cancel₀ _ hne
  have hs := ((hS.fun_mul (hb.fun_sub ha)).congr_of_eventuallyEq he.symm).unique
    ((hb.fun_pow (n+1)).fun_sub (ha.fun_pow (n+1)))
  refine ⟨s',hS,?_⟩
  refine (((ha.fun_pow (n+1)).fun_add ((ha.const_sub w).fun_mul hS)).sub_const
    (w^(n+1))).congr_deriv ?_
  have hK := Kpos n
  have hba := sub_pos.mpr (h.lo.trans h.hi)
  have h0 : S 0 = K n * w^n := by simp [S,A,B,h.slope]
  simp only [h0,drift_zero,Nat.add_sub_cancel,show ((n+1:ℕ):ℝ) = K n by simp [K]] at hs ⊢
  rw [← h.scale,alpha]
  field_simp at hs ⊢
  linear_combination (w-a)*hs

lemma Crest.improve (h : Crest n a b w) (hn : 1 ≤ n) (d e : ℝ)
    (R : ℝ → ℝ) (hR : Continuous R) (h0 : R w ≤ 0)
    (neg : d * alpha n a b w - e * (alpha n a b w + 1) < 1)
    (u : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 u, mixed (moving n a b d e) R t x < 1 := by
  obtain ⟨s',ds,dw⟩ := h.derivatives d e
  apply strict_near (n := n+1) isCompact_Icc hR _ dw ds
  · simp [moving,h.exact]
  · intro x hx hne
    simpa only [moving,drift_zero] using h.off hn hx.1 hne
  · linarith
  · intro t y
    unfold moving err;ring

def speed (n : ℕ) (w : ℝ) := w^(n+1)-99/100

lemma middle_sign (h : Crest n 1 b w) (hn : 1 ≤ n) :
    speed n w * alpha n 1 b w - 2/5 * (alpha n 1 b w + 1) < 1 := by
  have he := first_estimate hn h.first_point
  obtain ⟨ha,hb⟩ := h.alpha_bounds hn
  simp only [one_pow,one_mul] at hb
  unfold speed
  rcases le_total (w^(n+1)) (139/100) with hh|hh
  · nlinarith
  · nlinarith

lemma last_sign (h : Crest n 1 b w) (j : Crest n b c z) (hn : 1 ≤ n) :
    2/5 * alpha n b c z - 0 * (alpha n b c z + 1) < 1 := by
  have hs := j.peak
  unfold K at hs
  have hv := last_estimate j.left j.lo.le (h.bound hn) (by linarith)
  linarith [(j.alpha_bounds hn).2]

def flatLine (n : ℕ) (d t x : ℝ) := (drift n 1 d t)^(n+1)-x^(n+1)

lemma flat_sign (n : ℕ) (w : ℝ) (R : ℝ → ℝ) (hR : Continuous R)
    (h0 : R 0 ≤ w^(n+1)) (u : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ Icc 0 u, mixed (flatLine n (speed n w)) R t x < 1 := by
  have hd : HasDerivAt (fun t => flatLine n (speed n w) t 0) (-speed n w) 0 := by
    refine (((drift_der n 1 (speed n w)).fun_pow (n+1)).sub_const ((0:ℝ)^(n+1))).congr_deriv ?_
    rw [drift_zero,one_pow,show ((n+1:ℕ):ℝ) = K n by simp [K]]
    have := Kpos n
    field_simp
  apply strict_near (n := n+1) isCompact_Icc hR _ hd (hasDerivAt_const _ 0)
  · simp [flatLine]
  · intro x hx hx0
    have hp := pow_pos (lt_of_le_of_ne hx.1 (Ne.symm hx0)) (n+1)
    simp only [flatLine,drift_zero,one_pow];linarith
  · unfold speed;linarith
  · intro t y;unfold flatLine;ring
