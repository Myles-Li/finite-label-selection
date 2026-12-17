import FiniteLabels.Saddle

/-! A derivative-free uniqueness argument. Differences of two finite
secants bound the mass of *open* intervals, even for laws with atoms. -/
noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Saddle

def four (f : ℝ → ℝ) (x y d : ℝ) := (f x + f y) - (f (x+d) + f (y-d))
def hinge (s x : ℝ) := max (x-s) 0

lemma four_hinge {x y d : ℝ} (hd : 0 ≤ d) (_hs : d ≤ y-x) (a : ℝ) :
    four (hinge a) x y d ≤ d := by
  have hi : hinge a x ≤ hinge a (x+d) := max_le_max (by linarith) le_rfl
  have hj : hinge a y ≤ hinge a (y-d) + d := by
    unfold hinge
    exact max_le (by linarith [le_max_left (y-d-a) 0]) (by linarith [le_max_right (y-d-a) 0])
  unfold four;linarith

lemma outside {x y d a : ℝ} (hd : 0 ≤ d) (hs : d ≤ y-x) (ha : a ≤ x ∨ y ≤ a) :
    four (hinge a) x y d = 0 := by
  unfold four hinge
  rcases ha with h|h
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

lemma four_pair {a x y d : ℝ} (h : a ≤ x) (hd : 0 ≤ d) (hs : d ≤ y-x) :
    four (pairLoss a (b a)) x y d =
      (1-a)*four (hinge (b a)) x y d - 2*d*(y-x-d) := by
  have hv := outside (a := a) hd hs (Or.inl h)
  unfold four hinge at hv
  unfold four pairLoss hinge
  linear_combination (a+b a)*hv

variable (ν : ProbabilityMeasure (Space 3))

lemma four_mean (hν : Optimal ν) {x y d : ℝ} (hx : x ∈ Icc l h) (hy : y ∈ Icc l h)
    (hd : 0 ≤ d) (hs : d ≤ y-x) :
    ∫ p, four (kernel p) x y d ∂(ν : Measure (Space 3)) = 0 := by
  have hx' : x+d ∈ Icc l h := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have hy' : y-d ∈ Icc l h := ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have a (t z) : Integrable (fun p => kernel p t + kernel p z) (ν : Measure (Space 3)) :=
    (kernel_int ν _).add (kernel_int ν _)
  unfold four
  rw [integral_sub (a _ _) (a _ _),integral_add (kernel_int ν _) (kernel_int ν _),
    integral_add (kernel_int ν _) (kernel_int ν _),integral_kernel ν (active hx),
    integral_kernel ν (active hy),integral_kernel ν (active hx'),integral_kernel ν (active hy'),
    flat ν hν hx,flat ν hν hy,flat ν hν hx',flat ν hν hy',sub_self]

def firstLaw : Measure ℝ := Measure.map first (ν : Measure (Space 3))
instance first_prob : IsProbabilityMeasure (firstLaw ν) :=
  Measure.isProbabilityMeasure_map first_cont.aemeasurable

lemma test_interval (hν : Optimal ν) {u v : ℝ} (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) (_huv : u < v) (d : ℝ) (hd : 0 < d) (hg : d ≤ b v - b u) :
    2*(b v-b u-d) ≤ (firstLaw ν).real (Ioo u v) * (1-u) := by
  let A := first ⁻¹' Ioo u v
  have hm : MeasurableSet A := first_cont.measurable measurableSet_Ioo
  let f (p) := four (kernel p) (b u) (b v) d + 2*d*(b v-b u-d)
  let g := A.indicator (fun _ => (1-u)*d)
  have hi : Integrable (fun p => four (kernel p) (b u) (b v) d) (ν : Measure (Space 3)) :=
    ((kernel_int ν _).add (kernel_int ν _)).sub ((kernel_int ν _).add (kernel_int ν _))
  have hj : Integrable g (ν : Measure (Space 3)) := (integrable_const _).indicator hm
  have he : f ≤ᵐ[(ν : Measure (Space 3))] g := by
    filter_upwards [graph ν hν] with p hp
    have hz := hp.1
    dsimp only [f,kernel]
    rw [hp.2,four_pair (hz.2.trans (rl.le.trans (range_b hu).1)) hd.le hg,sub_add_cancel]
    by_cases hA : p ∈ A
    · rw [show g p = _ from Set.indicator_of_mem hA _]
      refine (mul_le_mul_of_nonneg_left (four_hinge hd.le hg _) (dn hz).le).trans ?_
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (show u ≤ first p from hA.1.le) _) hd.le
    · have h : b (first p) ≤ b u ∨ b v ≤ b (first p) := by
        rcases le_or_gt (first p) u with h|h
        · exact Or.inl (bmono.monotoneOn hz hu h)
        · exact Or.inr (bmono.monotoneOn hv hz (le_of_not_gt fun h' => hA ⟨h,h'⟩))
      rw [outside hd.le hg h,mul_zero]
      exact le_of_eq (Set.indicator_of_notMem hA _).symm
  have bound := integral_mono_ae (show Integrable f (ν : Measure (Space 3)) from hi.add
    (integrable_const _)) hj he
  unfold f g at bound
  rw [integral_add hi (integrable_const _),four_mean ν hν (range_b hu) (range_b hv) hd.le hg,
    integral_const,probReal_univ,one_smul,zero_add,integral_indicator_const _ hm,smul_eq_mul] at bound
  rw [firstLaw,Measure.real_def,Measure.map_apply first_cont.measurable measurableSet_Ioo]
  change _ ≤ (ν : Measure (Space 3)).real A * _
  apply le_of_mul_le_mul_right _ hd
  linarith

lemma interval_bound (hν : Optimal ν) {u v : ℝ} (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) (huv : u < v) :
    2*(b v-b u) ≤ (firstLaw ν).real (Ioo u v) * (1-u) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  let d := min (ε/4) (b v-b u)
  have hd : 0 < d := lt_min (by linarith) (sub_pos.mpr (bmono hu hv huv))
  linarith [test_interval ν hν hu hv huv d hd (min_le_right _ _),
    show d ≤ ε/4 from min_le_left _ _]
