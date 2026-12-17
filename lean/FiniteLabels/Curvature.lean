import FiniteLabels.Threshold

noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Asymptotic

/- Write k = n+2 and measure lengths in units of sqrt(F''/2).
The integral of this density squared gives the normalization for both limits. -/
def C (n : ℕ) : ℝ := ((n:ℝ)+2)*(n+1)/2
def density (n : ℕ) (x : ℝ) := Real.sqrt (C n * x^n)
def scale (n : ℕ) := Real.sqrt (C n) / ((n:ℝ)/2+1)
lemma Cpos (n) : 0 < C n := by unfold C; positivity
lemma scale_pos (n) : 0 < scale n := div_pos (Real.sqrt_pos.mpr (Cpos n)) (by positivity)
lemma norm_scale (n) : scale n ^ 2 = 2*((n:ℝ)+1)/(n+2) := by
  rw [scale,div_pow,Real.sq_sqrt (Cpos _).le]
  unfold C
  field_simp

lemma density_cont (n) : Continuous (density n) := by unfold density;fun_prop
lemma density_mono (n) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : density n x ≤ density n y :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy _) (Cpos _).le)
lemma pos (n) {x : ℝ} (hx : 0 < x) : 0 < density n x :=
  Real.sqrt_pos.mpr (mul_pos (Cpos _) (pow_pos hx _))
lemma nn (n x) : 0 ≤ density n x := Real.sqrt_nonneg _
lemma sq (n) {x : ℝ} (hx : 0 ≤ x) : (density n x)^2 = C n*x^n :=
  Real.sq_sqrt (mul_nonneg (Cpos n).le (pow_nonneg hx n))

lemma total (n : ℕ) : (∫ x in (0:ℝ)..1, density n x) = scale n := by
  have he : EqOn (density n) (fun x => Real.sqrt (C n)* x^((n:ℝ)/2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    rw [density,Real.sqrt_mul (Cpos _).le]
    dsimp
    rw [Real.sqrt_eq_rpow (x^n),← Real.rpow_natCast_mul hx.1,show (n:ℝ)*(1/2) = n/2 by ring]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n:ℝ)/2)),
    Real.one_rpow,Real.zero_rpow (by positivity),sub_zero,scale]
  ring

def shifted (n : ℕ) (d x : ℝ) := x^(n+2) - d^2*x^2

lemma derivative (n : ℕ) (d x : ℝ) :
    HasDerivAt (shifted n d) (((n:ℝ)+2)*x^(n+1)-d^2*(2*x)) x := by
  refine (((hasDerivAt_id' x).fun_pow (n+2)).fun_sub
    (((hasDerivAt_id' x).fun_pow 2).const_mul (d^2))).congr_deriv ?_
  simp

lemma second (n : ℕ) (d x : ℝ) :
    HasDerivAt (deriv (shifted n d)) (2*(C n*x^n-d^2)) x := by
  rw [show deriv (shifted n d) = _ from funext (fun u => (derivative n d u).deriv)]
  refine (((Peak.pow_der n x).const_mul ((n:ℝ)+2)).fun_sub
    (((hasDerivAt_id' x).const_mul 2).const_mul (d^2))).congr_deriv ?_
  unfold Peak.K C
  ring

variable {a b x t v u : ℝ}

lemma lower_shape (n) (ha : 0 ≤ a) :
    ConvexOn ℝ (Icc a b) (shifted n (density n a)) := by
  refine convexOn_of_deriv2_nonneg' (convex_Icc _ _) (fun x _ =>
    (derivative _ _ _).differentiableAt.differentiableWithinAt)
    (fun x _ => (second _ _ _).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 ≤ deriv (deriv _) x
  rw [(second _ _ _).deriv,sq _ ha]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hx.1 _) (Cpos n).le))

lemma upper_shape (n) (ha : 0 ≤ a) (hb : a ≤ b) :
    ConcaveOn ℝ (Icc a b) (shifted n (density n b)) := by
  refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _) (fun x _ =>
    (derivative _ _ _).differentiableAt.differentiableWithinAt)
    (fun x _ => (second _ _ _).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change deriv (deriv _) x ≤ 0
  rw [(second _ _ _).deriv,sq _ (ha.trans hb)]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hx.1) hx.2 _) (Cpos n).le))

lemma weights {a x b : ℝ} (hl : a ≤ x) (hr : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*a + t*b := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub hr le_rfl),?_⟩
  have := sub_pos.mpr h
  field_simp
  ring

lemma lower_chord (n) (ha : 0 ≤ a) (hua : a ≤ u) (huv : u ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (he : x = (1-t)*u+t*v) :
    (density n a)^2*(x-u)*(v-x) ≤ (1-t)*u^(n+2)+t*v^(n+2)-x^(n+2) := by
  have h := (lower_shape (b := v) n ha).2 (show u ∈ Icc a v from ⟨hua,huv⟩)
    ⟨hua.trans huv,le_rfl⟩ (sub_nonneg.mpr ht) ht0 (sub_add_cancel _ _)
  simp only [shifted,smul_eq_mul] at h
  rw [he];linarith

lemma upper_chord (n) (hu : 0 ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (ht0 : 0 ≤ t) (ht : t ≤ 1) (he : x = (1-t)*u+t*v) :
    (1-t)*u^(n+2)+t*v^(n+2)-x^(n+2) ≤ (density n b)^2*(x-u)*(v-x) := by
  have h := (upper_shape n hu (huv.trans hvb)).2 (show u ∈ Icc u b from ⟨le_rfl,huv.trans hvb⟩)
    ⟨huv,hvb⟩ (sub_nonneg.mpr ht) ht0 (sub_add_cancel _ _)
  simp only [shifted,smul_eq_mul] at h
  rw [he];linarith
