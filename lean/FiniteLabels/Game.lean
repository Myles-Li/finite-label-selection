import FiniteLabels.Public
import Mathlib.MeasureTheory.Measure.Prokhorov

open Finset MeasureTheory
noncomputable section
namespace FiniteLabels

/-- A maximum can be specified by upper tests and matching tests at every
smaller price. This form transfers directly to a supremum over vocabularies. -/
def Sharp (pay : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ x ∈ UnitI, pay x ≤ r) ∧ ∀ u < r, ∃ x ∈ UnitI, u < pay x

def Game {A : Type} (pay : A → ℝ → ℝ) (r : ℝ) : Prop :=
  (∃ a, ∀ x ∈ UnitI, pay a x ≤ r) ∧
    ∀ a u, u < r → ∃ x ∈ UnitI, u < pay a x

lemma game_unique {A : Type} {pay : A → ℝ → ℝ} {r t}
    (h : Game pay r) (h' : Game pay t) : r = t := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨b,hb⟩ := h'.1
  rcases lt_trichotomy r t with hl|he|hg
  · obtain ⟨x,hx,hh⟩ := h'.2 a _ hl; exact (hh.not_ge (ha x hx)).elim
  · exact he
  · obtain ⟨x,hx,hh⟩ := h.2 b _ hg; exact (hh.not_ge (hb x hx)).elim

theorem game_exists {A : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (pay : A → ℝ → ℝ) (hc : ∀ x ∈ UnitI, Continuous (fun a => pay a x))
    (hb : ∀ a x, x ∈ UnitI → 0 ≤ pay a x ∧ pay a x ≤ 1) : ∃ r, Game pay r := by
  let E (x : UnitI) := {p : A × ℝ | pay p.1 x ≤ p.2}
  let S : Set (A × ℝ) := (Set.univ ×ˢ UnitI) ∩ ⋂ x, E x
  have hS : IsCompact S := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_iInter fun x => isClosed_le ((hc x x.property).comp continuous_fst) continuous_snd)
  obtain ⟨a⟩ := ‹Nonempty A›
  have ne : S.Nonempty := ⟨(a,1),⟨Set.mem_univ _,zero_le_one,le_rfl⟩,
    Set.mem_iInter.mpr fun x => (hb a x x.property).2⟩
  obtain ⟨⟨b,r⟩,hr,hm⟩ := hS.exists_isMinOn ne continuous_snd.continuousOn
  refine ⟨r,⟨b,fun x hx => Set.mem_iInter.mp hr.2 ⟨x,hx⟩⟩,?_⟩
  intro c u hu
  by_contra! h
  have hu0 : 0 ≤ u := (hb c 0 ⟨le_rfl,zero_le_one⟩).1.trans (h 0 ⟨le_rfl,zero_le_one⟩)
  have hu1 : u ≤ 1 := hu.le.trans hr.1.2.2
  have hcu : (c,u) ∈ S := ⟨⟨Set.mem_univ _,hu0,hu1⟩,Set.mem_iInter.mpr fun x => h x x.property⟩
  exact hu.not_ge (hm hcu)

variable {m k : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]

def loss (k : ℕ) (p : Space m) (x : ℝ) := (asGrid p).profile k x - x^k
def risk (k : ℕ) (ν : ProbabilityMeasure (Space m)) (x : ℝ) :=
  ∫ p, loss k p x ∂(ν : Measure (Space m))

lemma loss_coord (hk : k ≠ 0) {x : ℝ} (hx : x ∈ UnitI) :
    Continuous (fun p : Space m => loss k p x) :=
  (profile_coord hk hx).sub continuous_const

lemma loss_range (hk : k ≠ 0) (p : Space m) (x : ℝ) (hx : x ∈ UnitI) :
    0 ≤ loss k p x ∧ loss k p x ≤ 1 := by
  have h := (asGrid p).monotone_profile hk hx ⟨zero_le_one,le_rfl⟩ hx.2
  rw [Grid.at_right _ hk] at h
  exact ⟨sub_nonneg.mpr ((asGrid p).above hk hx.1 hx.2),
    (sub_le_self _ (pow_nonneg hx.1 _)).trans h⟩

lemma loss_int (hk : k ≠ 0) {x : ℝ} (hx : x ∈ UnitI) (ν : ProbabilityMeasure (Space m)) :
    Integrable (fun p => loss k p x) (ν : Measure (Space m)) :=
  (loss_coord hk hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma risk_coord (hk : k ≠ 0) {x : ℝ} (hx : x ∈ UnitI) :
    Continuous (fun ν : ProbabilityMeasure (Space m) => risk k ν x) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun p => loss k p x,loss_coord hk hx⟩ : C(Space m,ℝ))

lemma risk_range (hk : k ≠ 0) (ν : ProbabilityMeasure (Space m)) (x) (hx : x ∈ UnitI) :
    0 ≤ risk k ν x ∧ risk k ν x ≤ 1 := by
  refine ⟨integral_nonneg (fun p => (loss_range hk p x hx).1),?_⟩
  have h := integral_mono (loss_int hk hx ν) (integrable_const (1:ℝ)) (fun p => (loss_range hk p x hx).2)
  simpa [risk] using h

theorem public_exists (hk : k ≠ 0) :
    ∃ r, Game (risk (m := m) k) r := by
  let : Nonempty (ProbabilityMeasure (Space m)) :=
    ⟨⟨Measure.dirac (Classical.arbitrary (Space m)),inferInstance⟩⟩
  exact game_exists _ (fun _ hx => risk_coord hk hx) (risk_range hk)

theorem fixed_exists (hk : k ≠ 0) :
    ∃ r, Game (loss (m := m) k) r :=
  game_exists _ (fun _ hx => loss_coord hk hx) (loss_range hk)

def atomic {A : Type} [MeasurableSpace A] (L : Lottery Ω) (p : Ω → A) : ProbabilityMeasure A :=
  ⟨Measure.sum fun o => ENNReal.ofReal (L.w o) • Measure.dirac (p o), by
    constructor
    refine (Measure.sum_apply (fun o => ENNReal.ofReal (L.w o) • Measure.dirac (p o))
      MeasurableSet.univ).trans ?_
    rw [tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => L.nn o),L.mass,ENNReal.ofReal_one]⟩

lemma atomic_integral {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    (L : Lottery Ω) (p : Ω → A) (f : A → ℝ) :
    ∫ a, f a ∂(atomic L p : Measure A) = ∑ o, L.w o * f (p o) := by
  change ∫ a, f a ∂(Measure.sum fun o => ENNReal.ofReal (L.w o) • Measure.dirac (p o)) = _
  rw [Measure.sum_fintype,integral_finsetSum_measure]
  · refine sum_congr rfl fun o _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (L.nn o),smul_eq_mul]
  · exact fun o _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma atomic_risk (k : ℕ) (L : Lottery Ω) (R : Ω → Grid m) (x : ℝ) :
    risk k (atomic L (fun o => asPoint (R o))) x =
      ∑ o, L.w o * ((R o).profile k x - x^k) := atomic_integral _ _ _
