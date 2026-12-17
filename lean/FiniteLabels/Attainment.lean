import FiniteLabels.Minimax

open MeasureTheory Finset
noncomputable section
namespace FiniteLabels
variable {m k : ℕ} [NeZero m]

lemma risk_cont (hk : k ≠ 0) (ν : ProbabilityMeasure (Space m)) :
    Continuous (fun x : UnitI => risk k ν x) := by
  let f (x : UnitI) (p : Space m) := loss k p x
  have hc : Continuous (Function.uncurry f) :=
    ((profile_joint hk).comp continuous_swap).sub
      ((continuous_subtype_val.comp continuous_fst).pow _)
  have h := continuous_parametric_integral_of_continuous
    (μ := (ν : Measure (Space m))) hc isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma maximum_risk (hk : k ≠ 0) (ν : ProbabilityMeasure (Space m)) :
    ∃ x ∈ UnitI, ∀ y ∈ UnitI, risk k ν y ≤ risk k ν x := by
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set UnitI).Nonempty) (risk_cont hk ν).continuousOn
  exact ⟨x,x.property,fun y hy => h (Set.mem_univ (⟨y,hy⟩ : UnitI))⟩

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (q p : Lottery T)

def records (q : Lottery T) (I : Type) [Fintype I] [DecidableEq I] (m : ℕ)
    (shared : Bool) : Set ((Bool ⊕ T) → ℝ) :=
  if shared then convexHull ℝ (Set.range (stat q (I := I) (m := m)))
  else Set.range (stat q (I := I) (m := m))

omit [NeZero m] in
lemma compact_records (shared : Bool) : IsCompact (records q I m shared) := by
  have h := isCompact_range (continuous_stat q (I := I) (m := m))
  cases shared
  · exact h
  · exact compact_hull h

def record {Ω : Type} [Fintype Ω] {q : T → ℝ} (U : Protocol Ω T I m q) : Bool ⊕ T → ℝ
  | .inl false => U.accept
  | .inl true => U.hit
  | .inr i => U.out i

omit [NeZero m] in
lemma record_fromRaw {Ω : Type} [Fintype Ω] (L : Lottery Ω) (R : Ω → Raw T I m) :
    record (fromRaw q L R) = ∑ o, L.w o • stat q (R o) := by
  funext d
  rw [Finset.sum_apply]
  rcases d with (_|i)
  · rename_i b
    cases b <;> simp only [record,Protocol.hit,Protocol.accept,stat,fromRaw,Pi.smul_apply,
      smul_eq_mul,mul_add,sum_add_distrib]
  · rfl

theorem record_iff (shared : Bool) (v : (Bool ⊕ T) → ℝ) :
    v ∈ records q I m shared ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (U : Protocol Ω T I m q.w),
        (shared = true ∨ Fintype.card Ω = 1) ∧ record U = v := by
  constructor
  · cases shared
    · rintro ⟨a,rfl⟩
      let L : Lottery Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
      exact ⟨Unit,inferInstance,fromRaw q L (fun _ => a),Or.inr (by simp),
        by simp [record_fromRaw,L]⟩
    · intro h
      change v ∈ convexHull ℝ (Set.range (stat q (I := I) (m := m))) at h
      obtain ⟨J,hj,w,y,hw,ht,hy,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
      choose R hr using hy
      refine ⟨J,hj,fromRaw q ⟨w,hw,ht⟩ R,Or.inl rfl,?_⟩
      simp only [record_fromRaw,hr]
  · rintro ⟨J,hj,U,hs,rfl⟩
    have hb (o : J) := to_raw q (U.chan o) (U.rule o) (funext (U.marg o))
    choose R hr hd using hb
    have he : fromRaw q U.coin R = U := by
      have ht : (fun o => joint q (R o)) = U.chan := funext hr
      have hy : (fun o => action (R o)) = U.rule := funext hd
      cases U
      simp only [fromRaw,Protocol.mk.injEq] at ht hy ⊢
      exact ⟨trivial,ht,hy⟩
    have hw := record_fromRaw q U.coin R
    rw [he] at hw
    rw [hw]
    cases shared
    · obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp (hs.resolve_left (by decide))
      refine ⟨R i,?_⟩
      have he' (j) : R j = R i := congrArg R (hi j)
      simp_rw [he',← sum_smul,U.coin.mass,one_smul]
    · exact (convex_convexHull ℝ _).sum_mem (fun i _ => U.coin.nn i) U.coin.mass
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self _))

theorem attained [Nonempty I] (shared : Bool) (which : Bool) :
    ∃ (Ω : Type) (_ : Fintype Ω) (U : Protocol Ω T I m q.w),
      (shared = true ∨ Fintype.card Ω = 1) ∧ U.out = p.w ∧
      ∀ v ∈ records q I m shared, (∀ i, v (.inr i) = p.w i) →
        v (.inl which) ≤ record U (.inl which) := by
  let S (i : T) := {v : Bool ⊕ T → ℝ | v (.inr i) = p.w i}
  have hc := (compact_records q (I := I) (m := m) shared).inter_right
    (isClosed_iInter (f := S) fun i => isClosed_eq (continuous_apply _) continuous_const)
  have feasible : ∃ v ∈ records q I m shared, ∀ i, v (.inr i) = p.w i := by
    let L : Lottery Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
    obtain ⟨U,_,hv,_⟩ := achieve L (fun _ => asGrid (Classical.arbitrary (Space m))) q p (I := I)
    exact ⟨record U,(record_iff q shared _).mpr
      ⟨Unit,inferInstance,U,Or.inr (by simp),rfl⟩,fun i => congrFun hv i⟩
  obtain ⟨v,hv,he⟩ := feasible
  obtain ⟨w,⟨hw,hℓ⟩,hmax⟩ := hc.exists_isMaxOn
    ⟨v,hv,Set.mem_iInter.mpr he⟩ (continuous_apply (.inl which)).continuousOn
  obtain ⟨Ω,inst,U,hs,rfl⟩ := (record_iff q shared w).mp hw
  exact ⟨Ω,inst,U,hs,funext (fun i => Set.mem_iInter.mp hℓ i),
    fun y hy h => hmax ⟨hy,Set.mem_iInter.mpr h⟩⟩
