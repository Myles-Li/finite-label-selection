import FiniteLabels.Dual
import FiniteLabels.Attainment

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Saddle
def first (p : Space 3) := (asGrid p).hi 0
def second (p : Space 3) := (asGrid p).hi 1
def kernel (p : Space 3) := pairLoss (first p) (second p)
def score (p : Space 3) := price (kernel p)

lemma active : Icc l h ⊆ UnitI := Icc_subset_Icc lp.le h1.le
lemma first_cont : Continuous first := continuous_hi _
lemma second_cont : Continuous second := continuous_hi _
lemma kern (p) {x} (hx : x ∈ UnitI) : kernel p x = loss 2 p x := (loss_three p hx).symm
lemma kernel_cont : Continuous (Function.uncurry kernel) := by
  have := first_cont
  have := second_cont
  unfold Function.uncurry kernel pairLoss
  fun_prop

lemma score_ge (p : Space 3) : K ≤ score p ∧
    (score p = K → first p ∈ Icc 0 r ∧ second p = b (first p)) :=
  (dual_pair (knot_range (asGrid p)).1 (knot_range (asGrid p)).2.1)

lemma score_draw {a} (ha : a ∈ Icc 0 r) : score (draw a) = K := by
  have e : (projIcc 0 r rp.le a).val = a := by simp [projIcc,max_eq_right ha.1,min_eq_right ha.2]
  let t := projIcc 0 r rp.le a
  have hx : first (draw a) = a := (hi0 t (b t) t.property.1 (brow t.property).le
    ((range_b t.property).2.trans h1.le)).trans e
  have hy : second (draw a) = b a := (hi1 t (b t) t.property.1 (brow t.property).le
    ((range_b t.property).2.trans h1.le)).trans (congrArg b e)
  rw [score,kernel,hx,hy]
  exact path_cost ha

def integrand (p : Space 3) (t : ℝ) := dens t * kernel p (b t)

variable (ν : ProbabilityMeasure (Space 3))
lemma double_int :
    Integrable (Function.uncurry integrand)
      ((ν : Measure (Space 3)).prod (volume.restrict (Icc 0 r))) := by
  have he := Measure.prod_restrict (μ := (ν : Measure (Space 3))) (ν := volume) univ (Icc 0 r)
  rw [Measure.restrict_univ] at he
  rw [he]
  apply ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
  have hd : ContinuousOn (fun z : Space 3 × ℝ => dens z.2) (univ ×ˢ Icc (0:ℝ) r) :=
    dc.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact hd.mul (kernel_cont.comp (continuous_fst.prodMk (bc.comp continuous_snd))).continuousOn

lemma price_form (f : ℝ → ℝ) :
    price f = f 0 + ((4*r*f l + atom*f h) + ∫ t in Icc (0:ℝ) r, dens t * f (b t)) := by
  rw [price,cost,intervalIntegral.integral_of_le rp.le,integral_Icc_eq_integral_Ioc]

lemma kernel_int (x : ℝ) :
    Integrable (fun p => kernel p x) (ν : Measure (Space 3)) :=
  (kernel_cont.comp (continuous_id.prodMk (continuous_const (y := x)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma score_int : Integrable score (ν : Measure (Space 3)) := by
  unfold score
  simp_rw [price_form]
  exact (kernel_int ν 0).add ((((kernel_int ν l).const_mul _).add
    ((kernel_int ν h).const_mul _)).add (double_int ν).integral_prod_left)

lemma integral_kernel {x} (hx : x ∈ UnitI) :
    ∫ p, kernel p x ∂(ν : Measure (Space 3)) = risk 2 ν x :=
  integral_congr_ae (Filter.Eventually.of_forall fun p => kern p hx)

/-- Exchange the order of the two integrals on the compact support. -/
theorem exchange :
    ∫ p, score p ∂(ν : Measure (Space 3)) = price (risk 2 ν) := by
  have ht : Integrable (fun p => ∫ t in Icc (0:ℝ) r, integrand p t) (ν : Measure (Space 3)) :=
    (double_int ν).integral_prod_left
  have hi : Integrable (fun p => 4*r*kernel p l + atom*kernel p h) (ν : Measure (Space 3)) :=
    ((kernel_int ν l).const_mul (4*r)).add ((kernel_int ν h).const_mul atom)
  have ht' : Integrable (fun p => 4*r*kernel p l + atom*kernel p h +
    ∫ t in Icc (0:ℝ) r, integrand p t) (ν : Measure (Space 3)) := hi.add ht
  have hs : (∫ p, ∫ t in Icc (0:ℝ) r, integrand p t ∂volume ∂(ν : Measure (Space 3))) =
      ∫ t in Icc (0:ℝ) r, dens t * risk 2 ν (b t) := by
    rw [integral_integral_swap (double_int ν)]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht' => ?_
    unfold integrand
    rw [integral_const_mul,integral_kernel ν (active (range_b ht'))]
  simp only [score,price_form]
  change (∫ p, kernel p 0 + (4*r*kernel p l + atom*kernel p h +
    ∫ t in Icc (0:ℝ) r, integrand p t) ∂(ν : Measure (Space 3))) = _
  rw [integral_add (kernel_int ν 0) ht',integral_add hi ht,
    integral_add ((kernel_int ν l).const_mul (4*r)) ((kernel_int ν h).const_mul atom),
    integral_const_mul,integral_const_mul,hs,integral_kernel ν ⟨le_rfl,zero_le_one⟩,
    integral_kernel ν (active ⟨le_rfl,lh.le⟩),integral_kernel ν (active ⟨lh.le,le_rfl⟩)]

lemma price_const (x : ℝ) : price (fun _ => x) = M*x := by
  have h := cost_mul x (fun _ => 1)
  rw [mass] at h
  simp only [mul_one] at h
  rw [price,h,M]
  ring

lemma normalize : K = M*V := by
  have h0 : risk 2 primal 0 = V :=
    (risk_eq_mean ⟨le_rfl,zero_le_one⟩).trans mean_zero
  have hv : EqOn (risk 2 primal) (fun _ => V) (Icc l h) :=
    fun x hx => (risk_eq_mean (active hx)).trans (plateau hx)
  have he : price (risk 2 primal) = M*V := by
    rw [← price_const,price,price,h0,cost_eq hv]
  rw [← exchange] at he
  refine Eq.trans ?_ he
  change K = ∫ p, score p ∂Measure.map draw (source : Measure ℝ)
  rw [integral_map draw_c.aemeasurable (score_int primal).aestronglyMeasurable]
  change K = ∫ x, score (draw x) ∂((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc 0 r))
  rw [integral_smul_measure,setIntegral_congr_fun measurableSet_Icc (fun _ hx => score_draw hx),
    integral_const,ENNReal.toReal_inv,ENNReal.toReal_ofReal rp.le,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal rp.le,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ rp.ne']

lemma risk_on : ContinuousOn (risk 2 ν) (Icc l h) :=
  (continuousOn_iff_continuous_domRestrict.mpr (risk_cont (by decide : 2 ≠ 0) ν)).mono active

lemma lower_price : M*V ≤ price (risk 2 ν) := by
  rw [← normalize,← exchange]
  have h := integral_mono (integrable_const K) (score_int ν) (fun p => (score_ge p).1)
  simpa using h

lemma upper_price {t : ℝ} (hh : ∀ x ∈ UnitI, risk 2 ν x ≤ t) :
    price (risk 2 ν) ≤ M*t := by
  rw [← price_const,price,price]
  exact add_le_add (hh 0 ⟨le_rfl,zero_le_one⟩) (cost_le (risk_on ν) continuousOn_const
    (fun _ hx => hh _ (active hx)))

theorem value : Game (risk (m := 3) 2) V := by
  refine ⟨⟨primal,primal_bound⟩,?_⟩
  intro μ u hu
  by_contra! h
  exact (mul_lt_mul_of_pos_left hu mp).not_ge ((lower_price μ).trans (upper_price μ h))

/-- Theorem 4A, exact value for both direct and actual hit regret. -/
theorem exact_minimax : Minimax (Fin 2) 3 ((3/(2+4*Real.sqrt 3))^2/3) true := by
  apply public_minimax
  rw [Fintype.card_fin]
  exact value

def Optimal (ν : ProbabilityMeasure (Space 3)) := ∀ x ∈ UnitI, risk 2 ν x ≤ V

lemma optimal_price (hν : Optimal ν) : price (risk 2 ν) = K :=
  (le_antisymm (upper_price ν hν) (lower_price ν)).trans normalize.symm

theorem graph (hν : Optimal ν) :
    ∀ᵐ p ∂(ν : Measure (Space 3)), first p ∈ Icc 0 r ∧ second p = b (first p) := by
  have hnn : 0 ≤ (fun p => score p - K) := fun p => sub_nonneg.mpr (score_ge p).1
  have hzero : ∫ p, score p - K ∂(ν : Measure (Space 3)) = 0 := by
    rw [integral_sub (score_int ν) (integrable_const K),exchange,optimal_price ν hν]
    simp
  have he := (integral_eq_zero_iff_of_nonneg hnn
    ((score_int ν).sub (integrable_const _))).mp hzero
  exact he.mono fun p hp => (score_ge p).2 (sub_eq_zero.mp hp)

theorem flat (hν : Optimal ν) {x} (hx : x ∈ Icc l h) : risk 2 ν x = V := by
  refine le_antisymm (hν x (active hx)) ?_
  by_contra! hl
  obtain ⟨u,hu,rfl⟩ := surj_b hx
  let f t := dens t * V
  let g t := dens t * risk 2 ν (b t)
  have hf : ContinuousOn f (Icc 0 r) := dc.mul continuousOn_const
  have hg : ContinuousOn g (Icc 0 r) :=
    dc.mul ((risk_on ν).comp bc.continuousOn fun _ ht => range_b ht)
  have hpos : 0 < ∫ t in (0:ℝ)..r, f t-g t :=
    intervalIntegral.integral_pos rp (hf.sub hg)
      (fun t ht => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (hν _ (active (range_b (Ioc_subset_Icc_self ht)))) (dp (Ioc_subset_Icc_self ht)).le))
      ⟨u,hu,sub_pos.mpr (mul_lt_mul_of_pos_left hl (dp hu))⟩
  rw [intervalIntegral.integral_sub (show IntervalIntegrable f volume 0 r from
    integrable_cost (f := fun _ => V) continuousOn_const) (show IntervalIntegrable g volume 0 r from
    integrable_cost (risk_on ν))] at hpos
  have hEq : price (fun _ => V) = price (risk 2 ν) := by
    rw [price_const,optimal_price ν hν,normalize]
  unfold price cost at hEq
  have hl' := mul_le_mul_of_nonneg_left (hν l (active ⟨le_rfl,lh.le⟩))
    (show 0 ≤ 4*r by linarith [rp])
  have hh' := mul_le_mul_of_nonneg_left (hν h (active ⟨lh.le,le_rfl⟩)) ap.le
  unfold f g at hpos
  linarith [hν 0 ⟨le_rfl,zero_le_one⟩]
