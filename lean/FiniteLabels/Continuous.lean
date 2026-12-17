import FiniteLabels.Barycenter

noncomputable section
open Finset MeasureTheory
namespace FiniteLabels

abbrev Simplex (D : Type) [Fintype D] := ↥(stdSimplex ℝ D)
abbrev Space (m : ℕ) := Simplex (Fin m)
abbrev UnitI := Set.Icc (0 : ℝ) 1

variable {m k : ℕ} [NeZero m] {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]

def asGrid (w : Space m) : Grid m := ⟨w.1,w.2.1,w.2.2⟩
def asPoint (P : Grid m) : Space m := ⟨P.len,P.nn,P.total⟩

omit [NeZero m] in
lemma continuous_lo (j : Fin m) : Continuous fun w : Space m => (asGrid w).lo j :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

omit [NeZero m] in
lemma continuous_hi (j : Fin m) : Continuous fun w : Space m => (asGrid w).hi j :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

/-- Closed-set proof that also handles repeated and collapsed knots. -/
lemma profile_joint (hk : k ≠ 0) :
    Continuous fun a : Space m × UnitI => (asGrid a.1).profile k a.2 := by
  let arg (p : (Space m × UnitI) × UnitI) : ℝ := p.1.2.val
  let lo (j : Fin m) (p : (Space m × UnitI) × UnitI) := (asGrid p.1.1).lo j
  let hi (j : Fin m) (p : (Space m × UnitI) × UnitI) := (asGrid p.1.1).hi j
  let mix (j : Fin m) (p : (Space m × UnitI) × UnitI) := (1-p.2.val) * lo j p + p.2.val * hi j p
  let val (j : Fin m) (p : (Space m × UnitI) × UnitI) := (asGrid p.1.1).chord k j p.2
  have cl (j) : Continuous (lo j) := (continuous_lo j).comp (continuous_fst.comp continuous_fst)
  have ch (j) : Continuous (hi j) := (continuous_hi j).comp (continuous_fst.comp continuous_fst)
  have ca : Continuous arg := by unfold arg; fun_prop
  have cm (j) : Continuous (mix j) := by unfold mix; fun_prop
  have cv (j) : Continuous (val j) := by
    unfold val Grid.chord
    by_cases hj : j = 0
    · simp only [if_pos hj]; exact (ch j).pow _
    · simp only [if_neg hj]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd) |>.mul
        ((cl j).pow _)).add ((continuous_subtype_val.comp continuous_snd).mul ((ch j).pow _))
  rw [continuous_iff_isClosed]
  intro s hs
  let E (j) := {p | arg p = mix j p} ∩ val j ⁻¹' s
  have he : (fun a : Space m × UnitI => (asGrid a.1).profile k a.2) ⁻¹' s =
      ⋃ j, Prod.fst '' E j := by
    ext a
    simp only [Set.mem_iUnion,Set.mem_image,E,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨j,t,ht,hu,hx,hv⟩ := (asGrid a.1).witness k a.2.property.1 a.2.property.2
      exact ⟨j,⟨a,⟨t,ht,hu⟩⟩,⟨hx,show (asGrid a.1).chord k j t ∈ s from hv ▸ h⟩,rfl⟩
    · rintro ⟨j,⟨a,t⟩,⟨hx,hv⟩,rfl⟩
      exact ((asGrid a.1).at_cell hk (j := j) (x := a.2) t.property.1 t.property.2 hx).symm ▸ hv
  rw [he]
  apply isClosed_iUnion_of_finite
  intro j
  have hc : IsClosed (E j) := (isClosed_eq ca (cm j)).inter (hs.preimage (cv j))
  let : CompactSpace (Space m) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  exact (hc.isCompact.image continuous_fst).isClosed

lemma profile_coord (hk : k ≠ 0) {x : ℝ} (hx : x ∈ UnitI) :
    Continuous (fun w : Space m => (asGrid w).profile k x) :=
  (profile_joint hk).comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : UnitI))))

lemma grid_range (hk : k ≠ 0) (q : Lottery T) :
    IsCompact (Set.range (fun (P : Grid m) (S : Finset T) => P.profile k (∑ i ∈ S, q.w i))) := by
  let : CompactSpace (Space m) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hc : Continuous (fun (w : Space m) (S : Finset T) => (asGrid w).profile k (∑ i ∈ S, q.w i)) :=
    continuous_pi fun S => profile_coord hk (subset_range q S)
  convert isCompact_range hc using 1
  ext v
  constructor
  · rintro ⟨P,rfl⟩; exact ⟨asPoint P,rfl⟩
  · rintro ⟨w,rfl⟩; exact ⟨asGrid w,rfl⟩

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  (G : X → Grid m) (q p : Lottery T)

/-- Exact realization under a possibly nonatomic grid law. The vector
of subset costs is preserved, including the empty subset. -/
theorem achieve_measure [Nonempty I]
    (hint : ∀ S : Finset T, Integrable
      (fun x => (G x).profile (Fintype.card I) (∑ i ∈ S, q.w i)) μ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (U : Protocol Ω T I m q.w), U.out = p.w ∧
      ∀ b : ℝ, 1 - U.accept ≤ b ↔ ∀ S : Finset T,
        (∫ x, (G x).profile (Fintype.card I) (∑ i ∈ S, q.w i) ∂μ) - (∑ i ∈ S, p.w i) ≤ b := by
  obtain ⟨Ω,inst,L,P,he⟩ := match_law μ _ (grid_range (m := m) (k := Fintype.card I)
    Fintype.card_pos.ne' q) G hint
  obtain ⟨U,_,hv,ha⟩ := achieve L P q p (I := I)
  refine ⟨Ω,inst,U,hv,fun b => ?_⟩
  rw [ha,budget_le]
  simp only [gap,avg,he]
