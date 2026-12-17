import FiniteLabels.Minimax
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.VecNotation

open Set Finset MeasureTheory
noncomputable section
namespace FiniteLabels

def singleKnot (a : ℝ) (ha : a ∈ UnitI) : Grid 2 :=
  ⟨![a,1-a],fun j => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ha.1
    · exact sub_nonneg.mpr ha.2,by simp [Fin.sum_univ_succ]⟩
def corner (p : Space 2) := (asGrid p).hi 0
lemma corner_range (p) : corner p ∈ UnitI :=
  ⟨((asGrid p).bounds 0).1.trans ((asGrid p).bounds 0).2.1,((asGrid p).bounds 0).2.2⟩

variable {k : ℕ}
def series (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i

lemma two_labels (hk : k ≠ 0) (p : Space 2) {x} (hx : x ∈ UnitI) :
    (asGrid p).profile k x = max ((corner p)^k) (1 - (1-x)*series k (corner p)) := by
  let P := asGrid p
  let a := corner p
  have he : (1-a)*series k a = 1-a^k := (mul_comm _ _).trans (geom_sum_mul_neg a _)
  have hp : 0 ≤ series k a := sum_nonneg fun i _ => pow_nonneg (corner_range p).1 _
  rcases le_total x a with h|h
  · rw [P.first_value hk hx.1 h]
    symm
    exact max_eq_left (by change 1-(1-x)*series k a ≤ a^k;nlinarith)
  · have lo : P.lo 1 = a := P.next_lo (i := 0) (by rfl)
    have hi : P.hi 1 = 1 := by
      change ∑ i ∈ Iic (⊤ : Fin 2), P.len i = 1
      rw [Finset.Iic_top,P.total]
    obtain ⟨t,ht,ht',heq⟩ := P.weight (x := x) (j := 1) ⟨lo.trans_le h,hx.2.trans_eq hi.symm⟩
    change P.profile k x = max (a^k) (1-(1-x)*series k a)
    rw [max_eq_right (by nlinarith : a^k ≤ 1-(1-x)*series k a),P.at_cell hk ht ht' heq,
      Grid.chord,if_neg (by decide : (1:Fin 2) ≠ 0),heq,lo,hi,one_pow]
    linear_combination (1-t)*he

variable (ν : ProbabilityMeasure (Space 2))
lemma moment_int (j : ℕ) : Integrable (fun p => corner p^j) (ν : Measure (Space 2)) :=
  ((continuous_hi (0:Fin 2)).pow j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma moment_order (hk : k ≠ 0) {a : ℝ} (ha : a ∈ UnitI)
    (he : ∫ p, corner p^k ∂(ν : Measure (Space 2)) = a^k) {j : ℕ} (hj : j ≤ k) :
    ∫ p, corner p^j ∂(ν : Measure (Space 2)) ≤ a^j := by
  let u := (j:ℝ)/(k:ℝ)
  have hk0 : 0 < (k:ℝ) := by positivity
  have hu : 0 ≤ u := by unfold u;positivity
  have hu1 : u ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hj)
  have f (x : ℝ) (hx : 0 ≤ x) : (x^k)^u = x^j := by
    rw [← Real.rpow_natCast_mul hx,show (k:ℝ)*u = (j:ℝ) from mul_div_cancel₀ _ hk0.ne',
      Real.rpow_natCast]
  have c : Continuous (fun x : ℝ => x^u) := Real.continuous_rpow_const hu
  have ci : Integrable ((fun x : ℝ => x^u) ∘ (fun p => corner p^k)) (ν : Measure (Space 2)) :=
    (c.comp ((continuous_hi (0:Fin 2)).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := (Real.concaveOn_rpow hu hu1).le_map_integral c.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun p => pow_nonneg (corner_range p).1 k)) (moment_int ν k) ci
  rw [he,f a ha.1] at h
  simpa only [show ∀ p, (corner p^k)^u = corner p^j from fun p => f _ (corner_range p).1] using h

theorem two_dominate (hk : k ≠ 0) : ∃ w : Space 2, ∀ x ∈ UnitI, loss k w x ≤ risk k ν x := by
  let μ := (ν : Measure (Space 2))
  let v := ∫ p, corner p^k ∂μ
  have hv : v ∈ UnitI := by
    refine ⟨integral_nonneg (fun p => pow_nonneg (corner_range p).1 _),?_⟩
    simpa using integral_mono (moment_int ν k) (integrable_const (1:ℝ))
      (fun p => pow_le_one₀ (corner_range p).1 (corner_range p).2)
  have ht : v ∈ Icc ((0:ℝ)^k) (1^k) := by simpa [zero_pow hk] using hv
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (f := fun x : ℝ => x^k) zero_le_one
    (continuous_id.pow k).continuousOn ht
  let w := asPoint (singleKnot a ha)
  have hw : corner w = a := by
    change (singleKnot a ha).hi 0 = a
    rw [Grid.join,Grid.first,zero_add]
    rfl
  have hs : Integrable (fun p => series k (corner p)) μ :=
    integrable_finsetSum _ (fun i _ => moment_int ν i)
  have avg : ∫ p, series k (corner p) ∂μ ≤ series k a := by
    unfold series
    rw [integral_finsetSum _ (fun i _ => moment_int ν i)]
    exact sum_le_sum fun i hi => moment_order ν hk ha he.symm (mem_range.mp hi).le
  refine ⟨w,fun x hx => ?_⟩
  have hi : Integrable (fun p : Space 2 => (asGrid p).profile k x) μ :=
    (profile_coord hk hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono (moment_int ν k) hi (fun p => by
    change corner p^k ≤ (asGrid p).profile k x
    rw [two_labels hk p hx];exact le_max_left _ _)
  have hi' : Integrable (fun p => 1 - (1-x)*series k (corner p)) μ :=
    (integrable_const (1:ℝ)).sub (hs.const_mul _)
  have up := integral_mono hi' hi (fun p => by
    change 1 - _ ≤ (asGrid p).profile k x
    rw [two_labels hk p hx];exact le_max_right _ _)
  rw [integral_sub (integrable_const _) (hs.const_mul _),integral_const_mul] at up
  simp only [integral_const,probReal_univ,one_smul] at up
  unfold risk loss
  rw [two_labels hk w hx,hw,integral_sub hi (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  exact sub_le_sub (max_le (he.trans_le lo)
    ((sub_le_sub le_rfl (mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr hx.2))).trans up)) le_rfl

lemma pure_public {m : ℕ} [NeZero m] (k : ℕ) (w : Space m) :
    ∃ μ : ProbabilityMeasure (Space m), risk k μ = loss k w := by
  let L : Lottery Unit := ⟨fun _ => 1, fun _ => zero_le_one,by simp⟩
  refine ⟨atomic L (fun _ => w),?_⟩
  funext x
  rw [risk,atomic_integral]
  simp [L]

lemma singleton_profile (hk : k ≠ 0) (p : Space 1) {x : ℝ} (hx : x ∈ UnitI) :
    loss k p x = 1 - x^k := by
  have e : (asGrid p).hi 0 = 1 := by
    change ∑ i ∈ Finset.Iic (⊤ : Fin 1), (asGrid p).len i = 1
    rw [Finset.Iic_top,Grid.total]
  rw [loss,Grid.first_value _ hk hx.1 (hx.2.trans_eq e.symm),e,one_pow]

lemma one_dominate (hk : k ≠ 0) (μ : ProbabilityMeasure (Space 1)) :
    ∃ w : Space 1, ∀ x ∈ UnitI, loss k w x ≤ risk k μ x := by
  refine ⟨Classical.arbitrary _,fun x hx => ?_⟩
  have he (p : Space 1) := singleton_profile hk p hx
  simp [risk,he]

theorem no_gain {m : ℕ} [NeZero m] {s t : ℝ} (hk : k ≠ 0) (hm : m ≤ 2)
    (hf : Game (loss (m := m) k) s) (hp : Game (risk (m := m) k) t) : s = t := by
  obtain ⟨w,hw⟩ := hf.1
  obtain ⟨μ,hμ⟩ := hp.1
  have hn : m ≠ 0 := NeZero.ne m
  have hd : ∃ u : Space m, ∀ x ∈ UnitI, loss k u x ≤ risk k μ x := by
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · exact one_dominate hk μ
    · exact two_dominate μ hk
  obtain ⟨u,hu⟩ := hd
  obtain ⟨σ,hσ⟩ := pure_public k w
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨x,hx,hh⟩ := hp.2 σ s h
    rw [hσ] at hh
    exact (hh.not_ge (hw x hx)).elim
  · exact h
  · obtain ⟨x,hx,hh⟩ := hf.2 u t h
    exact (hh.not_ge ((hu x hx).trans (hμ x hx))).elim
