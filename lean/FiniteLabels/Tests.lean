import FiniteLabels.Blocks

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Asymptotic
variable {m n N : ℕ} [NeZero m] {E : ℝ}

omit [NeZero m] in
lemma count_marks (P : Grid m) : (marks P).card ≤ m := by
  exact Finset.card_image_le.trans (by simp)

lemma fixed_lower (hN : 0 < N) (p : Space m) (he : ∀ x ∈ UnitI, loss (n+2) p x ≤ E) :
    (lo n N)^2 ≤ 4*((m:ℝ)+N)^2*E := by
  let P := asGrid p
  have h (i : ℕ) (hi : i ∈ Finset.range N) :=
    fixed_piece P n (block hN (Finset.mem_range.mp hi)).1
      (block hN (Finset.mem_range.mp hi)).2.1.le (block hN (Finset.mem_range.mp hi)).2.2 he
  have hsum := Finset.sum_le_sum h
  rw [← Finset.sum_mul] at hsum
  have hl : lo n N ≤ ((m:ℝ)+N)*(2*Real.sqrt E) := hsum.trans
    (mul_le_mul_of_nonneg_right (count hN _ (count_marks P)) (by positivity))
  have eh := ((loss_range (k := n+2) (by omega) p 0 ⟨le_rfl,zero_le_one⟩).1.trans
    (he 0 ⟨le_rfl,zero_le_one⟩))
  exact (pow_le_pow_left₀ (mass_bounds hN n).1 hl 2).trans_eq
    (by rw [mul_pow,mul_pow,Real.sq_sqrt eh];ring)

def test (n N : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range N, density n (edge N i) * ∫ x in edge N i..edge N (i+1), f x

lemma deterministic_test (hN : 0 < N) (p : Space m) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    3*d^2*lo n N - 6*test n N (loss (n+2) p) ≤ ((m:ℝ)+N)*(2*d^3) := by
  have H := Finset.sum_le_sum (s := Finset.range N) (fun i hi =>
    average_piece (asGrid p) n (block hN (Finset.mem_range.mp hi)).1
      (block hN (Finset.mem_range.mp hi)).2.1.le (block hN (Finset.mem_range.mp hi)).2.2 d hd)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at H
  refine le_trans (le_of_eq ?_) (H.trans (mul_le_mul_of_nonneg_right
    (count hN _ (count_marks _)) (by positivity)))
  simp only [test,lo,loss,Finset.mul_sum,mul_assoc]

lemma block_integrable (ν : ProbabilityMeasure (Space m)) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    Integrable (Function.uncurry (loss (m := m) (n+2)))
      ((ν : Measure (Space m)).prod (volume.restrict (Icc a b))) := by
  have he := Measure.prod_restrict (μ := (ν : Measure (Space m))) (ν := volume) univ (Icc a b)
  rw [Measure.restrict_univ] at he
  rw [he]
  apply ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
  rw [continuousOn_iff_continuous_domRestrict]
  let map : ↥((univ : Set (Space m)) ×ˢ Icc a b) → Space m × UnitI :=
    fun p => (p.val.1, ⟨p.val.2,Icc_subset_Icc ha hb p.property.2⟩)
  have hm : Continuous map := (continuous_fst.comp continuous_subtype_val).prodMk
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
  exact ((profile_joint (k := n+2) (by omega)).comp hm).sub
    ((continuous_snd.comp continuous_subtype_val).pow _)

lemma integral_test (ν : ProbabilityMeasure (Space m)) (hN : 0 < N) (n : ℕ) :
    Integrable (fun p => test n N (loss (n+2) p)) (ν : Measure (Space m)) ∧
    (∫ p, test n N (loss (n+2) p) ∂(ν : Measure (Space m))) = test n N (risk (n+2) ν) := by
  have e (f : ℝ → ℝ) (i) (hi : i ∈ Finset.range N) :
      (∫ x in edge N i..edge N (i+1), f x) = ∫ x in Icc (edge N i) (edge N (i+1)), f x := by
    rw [intervalIntegral.integral_of_le (block hN (Finset.mem_range.mp hi)).2.1.le,
      integral_Icc_eq_integral_Ioc]
  have g (i) (hi : i ∈ Finset.range N) := block_integrable ν n
    (block hN (Finset.mem_range.mp hi)).1 (block hN (Finset.mem_range.mp hi)).2.2
  have hint (i) (hi : i ∈ Finset.range N) : Integrable (fun p => density n (edge N i) *
      ∫ x in edge N i..edge N (i+1), loss (n+2) p x) (ν : Measure (Space m)) := by
    simp_rw [fun f => e f i hi]
    exact (g i hi).integral_prod_left.const_mul _
  unfold test
  refine ⟨integrable_finsetSum _ hint,?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,e _ i hi]
  simp_rw [fun f => e f i hi]
  exact congrArg (density n (edge N i) * ·) (integral_integral_swap (g i hi))

lemma public_lower (hN : 0 < N) (ν : ProbabilityMeasure (Space m))
    (he : ∀ x ∈ UnitI, risk (n+2) ν x ≤ E) :
    (lo n N)^2 ≤ 6*((m:ℝ)+N)^2*E := by
  have hne := (mass_bounds hN n).1
  let Z := (m:ℝ)+N
  have hZ : 0 < Z := by unfold Z;positivity
  have hE := (risk_range (k := n+2) (by omega) ν 0 ⟨le_rfl,zero_le_one⟩).1.trans (he _ ⟨le_rfl,zero_le_one⟩)
  rcases hne.eq_or_lt with hz|hz
  · rw [← hz];simp;positivity
  let d := lo n N / Z
  have hd : 0 < d := div_pos hz hZ
  obtain ⟨hint,ht⟩ := integral_test ν hN n
  have hh := integral_mono (μ := (ν : Measure (Space m)))
    (show Integrable (fun p => 3*d^2*lo n N - 6*test n N (loss (n+2) p)) _ from
      (integrable_const _).sub (hint.const_mul _))
    (integrable_const _) (fun p => deterministic_test hN p n hd.le)
  rw [integral_sub (integrable_const _) (hint.const_mul _),integral_const_mul (6:ℝ),ht] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  have ht' : test n N (risk (n+2) ν) ≤ E*lo n N := by
    unfold test lo
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨a,b,c⟩ := block hN (Finset.mem_range.mp hi)
    have hc : ContinuousOn (risk (n+2) ν) (Icc (edge N i) (edge N (i+1))) :=
      (continuousOn_iff_continuous_domRestrict.mpr (risk_cont (by omega : n+2 ≠ 0) ν)).mono
        (Icc_subset_Icc a c)
    have le := intervalIntegral.integral_mono_on b.le (μ := volume)
      (hc.mono (by rw [uIcc_of_le b.le])).intervalIntegrable
      (intervalIntegrable_const (c := E)) (fun x hx => he x (Icc_subset_Icc a c hx))
    rw [intervalIntegral.integral_const,smul_eq_mul] at le
    exact (mul_le_mul_of_nonneg_left le (nn n _)).trans_eq (by ring)
  have h1 : d^2*lo n N ≤ 6*E*lo n N := by
    have heq : d*Z = lo n N := div_mul_cancel₀ _ hZ.ne'
    change _ ≤ Z * _ at hh
    linarith only [ht',hh,congrArg (fun v => d^2*v) heq]
  have h2 := le_of_mul_le_mul_right h1 hz
  unfold d at h2
  rw [div_pow,div_le_iff₀ (by positivity)] at h2
  unfold Z at h2
  linarith
