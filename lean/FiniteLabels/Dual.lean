import FiniteLabels.Primal
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Saddle

def dens (t : ℝ) := 4*r/(1-t)^2
def cost (f : ℝ → ℝ) :=
  4*r*f l + atom*f h + ∫ t in (0:ℝ)..r, dens t * f (b t)
def price (f : ℝ → ℝ) := f 0 + cost f
def K := cost (fun x => (x-l)*(1-x))

lemma dn {t} (ht : t ∈ Icc (0:ℝ) r) : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt r1)
lemma dc : ContinuousOn dens (Icc 0 r) :=
  continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow _) fun _ ht =>
    pow_ne_zero _ (dn ht).ne'
lemma dp {t} (ht : t ∈ Icc (0:ℝ) r) : 0 < dens t :=
  div_pos (mul_pos (by norm_num) rp) (sq_pos_of_pos (dn ht))

lemma integrable_cost {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l h)) :
    IntervalIntegrable (fun t => dens t * f (b t)) volume 0 r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le rp.le]
  exact dc.mul (hf.comp bc.continuousOn (fun _ h => range_b h))

lemma cost_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l h)) (hg : ContinuousOn g (Icc l h))
    (hle : ∀ x ∈ Icc l h, f x ≤ g x) : cost f ≤ cost g := by
  unfold cost
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hle _ ⟨le_rfl,lh.le⟩) ?_)
    (mul_le_mul_of_nonneg_left (hle _ ⟨lh.le,le_rfl⟩) ap.le)) ?_
  · linarith [rp]
  · exact intervalIntegral.integral_mono_on rp.le (integrable_cost hf) (integrable_cost hg)
      fun t ht => mul_le_mul_of_nonneg_left (hle _ (range_b ht)) (dp ht).le

lemma cost_eq {f g : ℝ → ℝ} (he : EqOn f g (Icc l h)) : cost f = cost g := by
  have hi : (∫ t in (0:ℝ)..r, dens t * f (b t)) = ∫ t in (0:ℝ)..r, dens t * g (b t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le rp.le]
    exact fun t ht => congrArg (dens t * ·) (he (range_b ht))
  rw [cost,cost,hi,he (show l ∈ Icc l h from ⟨le_rfl,lh.le⟩),he (show h ∈ Icc l h from ⟨lh.le,le_rfl⟩)]

lemma cost_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc l h)) (hg : ContinuousOn g (Icc l h)) :
    cost (fun x => f x + g x) = cost f + cost g := by
  simp only [cost,mul_add,intervalIntegral.integral_add (integrable_cost hf) (integrable_cost hg)]
  ring

lemma cost_mul (a : ℝ) (f : ℝ → ℝ) :
    cost (fun x => a * f x) = a * cost f := by
  have he (t : ℝ) : dens t * (a * f (b t)) = a * (dens t * f (b t)) := by ring
  simp only [cost,he,intervalIntegral.integral_const_mul]
  ring

lemma deriv_b (a : ℝ) : HasDerivAt b ((1-a)/(2*r)) a := by
  have d := hasDerivAt_id' a
  have hu := ((((d.const_mul 2).fun_sub (d.pow 2)).div_const (4*r)).const_add l)
  refine hu.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma mass : cost (fun _ => 1) = 2*r/(1-h) := by
  have hd : ∀ t ∈ uIcc (0:ℝ) r, HasDerivAt (fun t => 4*r/(1-t)) (dens t * 1) t := by
    rw [uIcc_of_le rp.le]
    intro t ht
    refine ((hasDerivAt_const t (4*r)).div ((hasDerivAt_id' t).const_sub 1)
      (dn ht).ne').congr_deriv ?_
    simp [dens]
  rw [cost,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (integrable_cost continuousOn_const)]
  unfold atom
  ring

/-- Integrate the dual density in the parameter of the second knot. -/
lemma dual_hinge {u} (hu : u ∈ Icc 0 r) : cost (fun x => max (b u-x) 0) = 2*u := by
  let f t := dens t * max (b u - b t) 0
  have ci : ContinuousOn f (Icc 0 r) := dc.mul
    (((continuous_const.sub bc).max continuous_const).continuousOn)
  have il : IntervalIntegrable f volume 0 u :=
    (ci.mono (by rw [uIcc_of_le hu.1];exact Icc_subset_Icc_right hu.2)).intervalIntegrable
  have ir : IntervalIntegrable f volume u r :=
    (ci.mono (by rw [uIcc_of_le hu.2];exact Icc_subset_Icc_left hu.1)).intervalIntegrable
  have z : ∫ t in u..r, f t = 0 := by
    rw [← intervalIntegral.integral_zero (a := u) (b := r) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.2]
    intro t ht
    have h := bmono.monotoneOn hu ⟨hu.1.trans ht.1,ht.2⟩ ht.1
    simp [f,sub_nonpos.mpr h]
  let F t := 4*r*(b u-b t)/(1-t) + 2*t
  have hd : ∀ t ∈ uIcc 0 u, HasDerivAt F (f t) t := by
    rw [uIcc_of_le hu.1]
    intro t ht
    have hm : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans hu.2⟩
    have he := bmono.monotoneOn hm hu ht.2
    have d := hasDerivAt_id' t
    refine (((((deriv_b t).const_sub (b u)).const_mul (4*r)).div
      (d.const_sub 1) (dn hm).ne').fun_add (d.const_mul 2)).congr_deriv ?_
    have := rp
    have hpos := dn hm
    dsimp [f,dens]
    rw [max_eq_left (sub_nonneg.mpr he)]
    field_simp
    ring
  have he := range_b hu
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,z,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd il]
  simp only [F,b0,max_eq_left (sub_nonneg.mpr he.1),max_eq_right (sub_nonpos.mpr he.2)]
  ring

lemma moment : cost (fun x => 1-x) = 4*r := by
  have hq := dual_hinge (u := r) ⟨rp.le,le_rfl⟩
  rw [br] at hq
  have he : EqOn (fun x : ℝ => 1-x) (fun x => max (h-x) 0+(1-h)*1) (Icc l h) := by
    intro x hx;dsimp; rw [max_eq_left (sub_nonneg.mpr hx.2)];ring
  rw [cost_eq he,cost_add (by fun_prop) (by fun_prop),hq,cost_mul (1-h) (fun _ => 1),mass,
    mul_div_cancel₀ _ (sub_pos.mpr h1).ne']
  ring

lemma cost_equal_ends {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc l h)) (hg : ContinuousOn g (Icc l h))
    (hle : ∀ x ∈ Icc l h, f x ≤ g x) (he : cost f = cost g) :
    f l = g l ∧ f h = g h := by
  have hi := intervalIntegral.integral_mono_on rp.le (integrable_cost hf) (integrable_cost hg)
    (fun t ht => mul_le_mul_of_nonneg_left (hle _ (range_b ht)) (dp ht).le)
  have a := hle l ⟨le_rfl,lh.le⟩
  have c := hle h ⟨lh.le,le_rfl⟩
  have hp : 0 < 4*r := by linarith [rp]
  unfold cost at he
  constructor
  · apply le_antisymm a
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt hp,mul_le_mul_of_nonneg_left c ap.le]
  · apply le_antisymm c
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt ap,mul_le_mul_of_nonneg_left a hp.le]

def minor (a v x : ℝ) := (x-l)*(1-x)+(l-v)*(1-x)+(1-a)*max (v-x) 0

lemma minor_left {a x v : ℝ} (h : x ≤ v) : minor a v x = (x-a)*(v-x) := by
  rw [minor,max_eq_left (sub_nonneg.mpr h)];ring

lemma minor_right {a x v : ℝ} (h : v ≤ x) : minor a v x = (x-v)*(1-x) := by
  rw [minor,max_eq_right (sub_nonpos.mpr h)];ring

lemma minor_cost (a : ℝ) {u : ℝ} (hu : u ∈ Icc 0 r) :
    a^2 + cost (minor a (b u)) = K+(a-u)^2 := by
  unfold minor
  rw [cost_add (by fun_prop) (by fun_prop),cost_add (by fun_prop) (by fun_prop),
    cost_mul (l-b u) (fun x => 1-x),moment,
    cost_mul (1-a) (fun x => max (b u-x) 0),dual_hinge hu]
  unfold K b
  have := rp
  field_simp
  ring

lemma path_cost {u : ℝ} (hu : u ∈ Icc 0 r) :
    price (pairLoss u (b u)) = K := by
  have e : EqOn (pairLoss u (b u)) (minor u (b u)) (Icc l h) := by
    intro x hx
    have h1 := hu.2.trans (rl.le.trans hx.1)
    rcases le_total x (b u) with h|h
    · rw [middle_pair h1 h,minor_left h]
    · rw [last_pair (brow hu).le h,minor_right h]
  rw [price,cost_eq e,first_pair (brow hu).le hu.1]
  linarith [minor_cost u hu]

def clip (y : ℝ) := max l (min h y)

lemma minor_le {a y : ℝ} (_ha : 0 ≤ a) (hay : a ≤ y) (x : ℝ) (hx : x ∈ Icc l h) :
    minor a (clip y) x ≤ pairLoss a y x := by
  have hv : clip y ≤ h := max_le lh.le (min_le_left _ _)
  have hu := hx.2.trans h1.le
  rcases le_total x a with hx0|hx0
  · rw [first_pair hay hx0]
    have ht : x ≤ clip y := le_max_of_le_right (le_min hx.2 (hx0.trans hay))
    rw [minor_left ht]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx0) (sub_nonneg.mpr ht)).trans
      (sub_nonneg.mpr (pow_le_pow_left₀ (lp.le.trans hx.1) hx0 _))
  rcases le_total y x with h2|h2
  · have hxv : clip y ≤ x := max_le hx.1 ((min_le_right _ _).trans h2)
    rw [minor_right hxv,last_pair hay h2]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (le_max_of_le_right
      (le_min (h2.trans hx.2) le_rfl)) _) (sub_nonneg.mpr hu)
  · have hxv : x ≤ clip y := le_max_of_le_right (le_min hx.2 h2)
    rw [minor_left hxv,middle_pair hx0 h2]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (max_le (hx.1.trans h2) (min_le_right _ _)) le_rfl) (sub_nonneg.mpr hx0)

/-- Both equality constraints matter. The endpoint atoms exclude a second
knot beyond the active interval, including the degenerate cases. -/
theorem dual_pair {a y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) :
    K ≤ price (pairLoss a y) ∧
    (price (pairLoss a y) = K → a ∈ Icc 0 r ∧ y = b a) := by
  have hclip : clip y ∈ Icc l h := ⟨le_max_left _ _,max_le lh.le (min_le_left _ _)⟩
  obtain ⟨u,hu,he⟩ := surj_b hclip
  have hc : ContinuousOn (minor a (clip y)) (Icc l h) := by unfold minor;fun_prop
  have hd : ContinuousOn (pairLoss a y) (Icc l h) := by unfold pairLoss;fun_prop
  have le := cost_le hc hd (minor_le ha hay)
  have hs := minor_cost a hu
  rw [he] at hs
  have hp : price (pairLoss a y) = a^2 + cost (pairLoss a y) := by
    rw [price,first_pair hay ha];ring
  refine ⟨by linarith [sq_nonneg (a-u)],?_⟩
  intro hv
  have heq : cost (minor a (clip y)) = cost (pairLoss a y) := by
    linarith [sq_nonneg (a-u)]
  have heu : a = u := by nlinarith [sq_nonneg (a-u)]
  subst a
  obtain ⟨hl,hh⟩ := cost_equal_ends hc hd (minor_le ha hay) heq
  refine ⟨hu,?_⟩
  rw [he]
  rcases lt_trichotomy y l with h0|h0|h0
  · have v : clip y = l := max_eq_left ((min_le_right _ _).trans h0.le)
    rw [v,minor_right le_rfl,last_pair hay h0.le] at hl
    nlinarith [mul_pos (sub_pos.mpr h0) (sub_pos.mpr (lh.trans h1))]
  · simp [clip,h0,lh.le]
  rcases le_total y h with h2|h2
  · simp [clip,h2,h0.le]
  · have v : clip y = h := by unfold clip;rw [min_eq_left h2,max_eq_right lh.le]
    rw [v,minor_left le_rfl,middle_pair (hu.2.trans (rl.le.trans lh.le)) h2] at hh
    have h3 : 0 < h-u := sub_pos.mpr (hu.2.trans_lt (rl.trans lh))
    have : y = h := by
      by_contra hne
      nlinarith [mul_pos h3 (sub_pos.mpr (lt_of_le_of_ne h2 (Ne.symm hne)))]
    exact this.trans v.symm
