import FiniteLabels.Parameters
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set intervalIntegral

noncomputable section
namespace FiniteLabels.Saddle

def source : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal r)⁻¹ • volume.restrict (Icc 0 r),by
    constructor
    simp [Real.volume_Icc,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr rp)
      ENNReal.ofReal_ne_top]⟩

def draw (x : ℝ) := path (Set.projIcc 0 r rp.le x)
lemma draw_c : Continuous draw := path_c.comp continuous_projIcc
def primal : ProbabilityMeasure (Space 3) := source.map draw_c.aemeasurable

def mean (x : ℝ) := (∫ a in (0:ℝ)..r, pairLoss a (b a) x) / r

lemma uniform_evaluation (f : Space 3 → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂(primal : Measure (Space 3)) = (∫ a in (0:ℝ)..r, f (draw a)) / r := by
  change ∫ p, f p ∂(Measure.map draw (source : Measure ℝ)) = _
  rw [integral_map draw_c.aemeasurable hf.aestronglyMeasurable]
  change (∫ x, f (draw x) ∂((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc 0 r))) = _
  rw [MeasureTheory.integral_smul_measure,integral_Icc_eq_integral_Ioc,integral_of_le rp.le,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal rp.le,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma risk_eq_mean {x : ℝ} (hx : x ∈ UnitI) : risk 2 primal x = mean x := by
  rw [risk,uniform_evaluation _ (loss_coord (by decide : 2 ≠ 0) hx)]
  unfold mean
  congr 1
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le rp.le] at ha
  rw [draw,path_value _ hx]
  simp [Set.projIcc,max_eq_right ha.1,min_eq_right ha.2]

lemma cubic (A B C D t : ℝ) (f : ℝ → ℝ)
    (h : ∀ a, f a = A+B*a+C*a^2+D*a^3) :
    (∫ a in (0:ℝ)..t, f a) = A*t+B*t^2/2+C*t^3/3+D*t^4/4 := by
  rw [show f = _ from funext h]
  have add {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :=
    intervalIntegral.integral_add (hu.intervalIntegrable (μ := volume) 0 t)
      (hv.intervalIntegrable 0 t)
  rw [add (by fun_prop) (by fun_prop),add (by fun_prop) (by fun_prop),
    add (by fun_prop) (by fun_prop),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow,integral_pow]
  norm_num
  ring

lemma piecewiseIntegral {f g : ℝ → ℝ} {t : ℝ} (hf : Continuous f) (_hg : Continuous g)
    (ht : t ∈ Icc 0 r) (hl : ∀ a ∈ Icc 0 t, f a = g a)
    (hr : ∀ a ∈ Icc t r, f a = 0) :
    (∫ a in (0:ℝ)..r, f a) = ∫ a in (0:ℝ)..t, g a := by
  have h1 : EqOn f g (uIcc 0 t) := by rw [uIcc_of_le ht.1];exact fun a ha => hl a ha
  have h2 : EqOn f (fun _ => 0) (uIcc t r) := by rw [uIcc_of_le ht.2];exact fun a ha => hr a ha
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t r),
    intervalIntegral.integral_congr h1,intervalIntegral.integral_congr h2,
    intervalIntegral.integral_zero,add_zero]

lemma inner_integral (x : ℝ) :
    (∫ a in (0:ℝ)..r, (x-a)*(b a-x)) = r*(V-(x-l)^2) := by
  rw [cubic (x*(l-x)) (x/(2*r)-l+x) (-(x+2)/(4*r)) (1/(4*r)) r _ (by intro;unfold b;ring)]
  unfold V l
  have := rp
  field_simp
  linear_combination -192 * eqn

lemma second_integral (x t : ℝ) :
    (∫ a in (0:ℝ)..t, (1-a)*(x-b a)) = r*((x-l)^2-(x-b t)^2) := by
  rw [cubic (x-l) (l-x-1/(2*r)) (3/(4*r)) (-1/(4*r)) t _ (by intro;unfold b;ring)]
  unfold b
  have := rp
  field_simp
  ring

lemma side_integral (x : ℝ) :
    (∫ a in (0:ℝ)..x, (a+b a)*(x-a)) =
      (x^2/(48*r))*(24*r*l + (8*r+4)*x-x^2) := by
  rw [cubic (x*l) (x+x/(2*r)-l) (-1-(2+x)/(4*r)) (1/(4*r)) x _ (by intro;unfold b;ring)]
  have := rp
  field_simp
  ring

lemma low_mean {x} (hx : x ∈ Icc 0 r) :
    mean x = V + x^2/(48*r^2)*(24*r*l - 48*r^2 + (8*r+4)*x-x^2) := by
  let f := fun a => a^2-x^2
  let g := fun a => (a+b a)*max (x-a) 0
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; have := bc; fun_prop
  have he : EqOn (fun a => pairLoss a (b a) x) (fun a => f a + g a) (uIcc 0 r) := by
    rw [uIcc_of_le rp.le]
    intro a ha
    have h := hx.2.trans (rl.le.trans (range_b ha).1)
    simp [pairLoss,max_eq_right (sub_nonpos.mpr h),f,g]
  have hg : (∫ a in (0:ℝ)..r, g a) = ∫ a in (0:ℝ)..x, (a+b a)*(x-a) := by
    refine piecewiseIntegral cg (by have := bc;fun_prop) hx ?_ ?_
    · exact fun a ha => by simp [g,max_eq_left (sub_nonneg.mpr ha.2)]
    · exact fun a ha => by simp [g,max_eq_right (sub_nonpos.mpr ha.1)]
  rw [mean,intervalIntegral.integral_congr he,intervalIntegral.integral_add
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),hg,side_integral,
    cubic (-x^2) 0 1 0 r f (by intro;unfold f;ring)]
  unfold V
  have := rp
  field_simp
  ring

lemma high_mean {x t : ℝ} (hx : r ≤ x) (ht : t ∈ Icc 0 r)
    (hlo : ∀ a ∈ Icc 0 t, (1-a)*max (x-b a) 0 = (1-a)*(x-b a))
    (hhi : ∀ a ∈ Icc t r, (1-a)*max (x-b a) 0 = 0) :
    mean x = V - (x-b t)^2 := by
  let f := fun a => (x-a)*(b a-x)
  let g := fun a => (1-a)*max (x-b a) 0
  have cf : Continuous f := by unfold f;have := bc;fun_prop
  have cg : Continuous g := by unfold g;have := bc;fun_prop
  have he : EqOn (fun a => pairLoss a (b a) x) (fun a => f a + g a) (uIcc 0 r) := by
    rw [uIcc_of_le rp.le]
    intro a ha
    dsimp only [pairLoss,f,g]
    rw [max_eq_left (sub_nonneg.mpr (ha.2.trans hx))]
    ring
  have hg : (∫ a in (0:ℝ)..r, g a) = ∫ a in (0:ℝ)..t, (1-a)*(x-b a) :=
    piecewiseIntegral cg (by have := bc;fun_prop) ht hlo hhi
  rw [mean,intervalIntegral.integral_congr he,intervalIntegral.integral_add
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),hg,second_integral]
  unfold f
  rw [inner_integral]
  have := rp
  field_simp
  ring

lemma middle_mean {x : ℝ} (hx : r ≤ x) (hl : x ≤ l) : mean x = V - (x-l)^2 := by
  have e : (∫ a in (0:ℝ)..r, pairLoss a (b a) x) = ∫ a in (0:ℝ)..r, (x-a)*(b a-x) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le rp.le]
    exact fun a ha => middle_pair (ha.2.trans hx) (hl.trans (range_b ha).1)
  rw [mean,e,inner_integral,mul_div_cancel_left₀ _ rp.ne']

lemma upper_mean {x : ℝ} (hx : h ≤ x) : mean x = V - (x-h)^2 := by
  have e : (∫ a in (0:ℝ)..r, pairLoss a (b a) x) = ∫ a in (0:ℝ)..r, (x-b a)*(1-x) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le rp.le]
    exact fun a ha => last_pair (brow ha).le ((range_b ha).2.trans hx)
  rw [mean,e,cubic ((x-l)*(1-x)) (-(1-x)/(2*r)) ((1-x)/(4*r)) 0 r _
    (by intro;unfold b;ring),Vh]
  unfold h l
  have := rp
  field_simp
  ring

lemma plateau {x : ℝ} (hx : x ∈ Icc l h) : mean x = V := by
  obtain ⟨a,ha,rfl⟩ := surj_b hx
  rw [high_mean (rl.le.trans hx.1) ha]
  · simp
  · intro c hc
    have h1 := bmono.monotoneOn (show c ∈ Icc 0 r from ⟨hc.1,hc.2.trans ha.2⟩) ha hc.2
    rw [max_eq_left (sub_nonneg.mpr h1)]
  · intro c hc
    have h1 := bmono.monotoneOn ha (show c ∈ Icc 0 r from ⟨ha.1.trans hc.1,hc.2⟩) hc.1
    simp [max_eq_right (sub_nonpos.mpr h1)]

lemma mean_zero : mean 0 = V := by rw [low_mean ⟨le_rfl,rp.le⟩];ring

theorem primal_bound (x : ℝ) (hx : x ∈ UnitI) : risk 2 primal x ≤ V := by
  rw [risk_eq_mean hx]
  rcases le_total x r with h0|h0
  · rw [low_mean ⟨hx.1,h0⟩]
    refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    have hv := mul_le_mul_of_nonneg_left h0 (by linarith [rp] : 0 ≤ 8*r+4)
    unfold l
    nlinarith [sq_nonneg x,mul_neg_of_pos_of_neg rp (show 5-15*r < 0 by linarith [rs])]
  rcases le_total x l with h1'|h1'
  · rw [middle_mean h0 h1'];exact sub_le_self _ (sq_nonneg _)
  rcases le_total x h with h2|h2
  · exact (plateau ⟨h1',h2⟩).le
  rw [upper_mean h2]
  exact sub_le_self _ (sq_nonneg _)
