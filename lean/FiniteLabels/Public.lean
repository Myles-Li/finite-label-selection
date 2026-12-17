import FiniteLabels.Continuous
open Finset MeasureTheory
noncomputable section
namespace FiniteLabels

/-- Token-to-label rows and a categorical action for each observed list.
Left outcomes name a position, right outcomes name a replacement token. -/
abbrev Raw (T I : Type) [Fintype T] [Fintype I] (m : ℕ) :=
  (T → Space m) × ((I → Fin m) → Simplex (I ⊕ T))

variable {m : ℕ} {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]
    (q : Lottery T)

def joint (r : Raw T I m) : Joint T (Fin m) where
  w i g := q.w i * (r.1 i).1 g
  nn i g := mul_nonneg (q.nn i) ((r.1 i).2.1 g)
  mass := by
    have h (i) : ∑ g, (r.1 i).1 g = 1 := (r.1 i).2.2
    simp [← mul_sum,h,q.mass]

def action (r : Raw T I m) : Action T (Fin m) I where
  pick z j := (r.2 z).1 (.inl j)
  fresh z i := (r.2 z).1 (.inr i)
  nn z j := (r.2 z).2.1 _
  fnn z i := (r.2 z).2.1 _
  total z := by rw [← Fintype.sum_sum_type]; exact (r.2 z).2.2

omit [DecidableEq I] in
lemma joint_marg (r : Raw T I m) (i) : (joint q r).q i = q.w i := by
  simp only [Joint.q,joint,← mul_sum,show ∑ g, (r.1 i).1 g = 1 from (r.1 i).2.2,mul_one]

def stat (r : Raw T I m) (d : Bool ⊕ T) :=
  match d with
  | .inl false => ∑ i, direct (joint q r) (action r) i
  | .inl true => (∑ i, direct (joint q r) (action r) i) + coincidence (joint q r) (action r)
  | .inr i => direct (joint q r) (action r) i + fallback (joint q r) (action r) i

lemma continuous_stat : Continuous (stat q (I := I) (m := m)) := by
  classical
  have hc (i g) : Continuous fun r : Raw T I m => (joint q r).w i g :=
    continuous_const.mul ((continuous_apply g).comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)))
  have act (z : I → Fin m) (a : I ⊕ T) :
      Continuous fun r : Raw T I m => (r.2 z).1 a :=
    (continuous_apply a).comp (continuous_subtype_val.comp ((continuous_apply z).comp continuous_snd))
  have hp (z j) : Continuous fun r : Raw T I m => (action r).pick z j :=
    act z _
  have hf (z i) : Continuous fun r : Raw T I m => (action r).fresh z i :=
    act z _
  have hl (z : I → Fin m) (xs : I → T) : Continuous fun r : Raw T I m => lists (joint q r) z xs :=
    continuous_finsetProd univ fun j _ => hc (xs j) (z j)
  have hd (i) : Continuous fun r : Raw T I m => direct (joint q r) (action r) i := by
    unfold direct
    refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun j _ =>
      (hp z j).mul (continuous_finsetSum _ fun xs _ => ?_)
    by_cases h : xs j = i
    · simp only [if_pos h]; exact hl _ _
    · simp only [if_neg h]; exact continuous_const
  have ha : Continuous fun r : Raw T I m => ∑ i, direct (joint q r) (action r) i :=
    continuous_finsetSum _ fun i _ => hd i
  refine continuous_pi fun d => ?_
  cases d with
  | inl u =>
    cases u with
    | false => exact ha
    | true =>
      refine ha.add ?_
      change Continuous fun r : Raw T I m => coincidence (joint q r) (action r)
      unfold coincidence
      refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun i _ =>
        (hf z i).mul (continuous_finsetSum _ fun xs _ => ?_)
      by_cases h : ∃ j, xs j = i
      · simp only [if_pos h]; exact hl _ _
      · simp only [if_neg h]; exact continuous_const
  | inr i =>
    refine (hd i).add ?_
    change Continuous fun r : Raw T I m => fallback (joint q r) (action r) i
    unfold fallback seen Joint.Q
    exact continuous_finsetSum _ fun z _ =>
      (continuous_finsetProd _ fun j _ => continuous_finsetSum _ fun x _ => hc x (z j)).mul (hf z i)

def fromRaw (L : Lottery Ω) (R : Ω → Raw T I m) : Protocol Ω T I m q.w where
  coin := L
  chan o := joint q (R o)
  rule o := action (R o)
  marg o := joint_marg q (R o)

/-- Exact reduction of arbitrary seed spaces. This preserves both the direct
probability and actual hits, not only the target output vector. -/
theorem finite_public {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → Raw T I m) (h : ∀ i, Integrable (fun x => stat q (R x) i) μ) :
    ∃ (J : Type) (_ : Fintype J) (U : Protocol J T I m q.w),
      U.accept = (∫ x, stat q (R x) (.inl false) ∂μ) ∧
      U.hit = (∫ x, stat q (R x) (.inl true) ∂μ) ∧
      (∀ i, U.out i = ∫ x, stat q (R x) (.inr i) ∂μ) := by
  obtain ⟨J,inst,L,P,he⟩ := match_law μ (stat q) (isCompact_range (continuous_stat q)) R h
  refine ⟨J,inst,fromRaw q L P,he (.inl false),?_,fun i => he (.inr i)⟩
  rw [← he]
  simp only [stat,Protocol.hit,Protocol.accept,fromRaw,mul_add,sum_add_distrib]

omit [DecidableEq I] in
/-- The joint-table representation used in the construction can always
be implemented by a stochastic encoder, even on zero-probability rows. -/
theorem to_raw [NeZero m] (W : Joint T (Fin m)) (D : Action T (Fin m) I)
    (h : W.q = q.w) : ∃ r : Raw T I m, joint q r = W ∧ action r = D := by
  let f (i : T) (g : Fin m) :=
    if q.w i = 0 then (if g = 0 then (1:ℝ) else 0) else W.w i g / q.w i
  have h1 (i) : f i ∈ stdSimplex ℝ (Fin m) := by
    by_cases hi : q.w i = 0
    · exact ⟨fun j => by simp [f,hi]; split <;> simp,by simp [f,hi]⟩
    · refine ⟨fun j => by simp only [f,if_neg hi];exact div_nonneg (W.nn _ _) (q.nn i),?_⟩
      have hs : ∑ g, W.w i g = q.w i := congrFun h i
      simp only [f,if_neg hi,div_eq_mul_inv,← sum_mul,hs,mul_inv_cancel₀ hi]
  let b (z) := Sum.elim (D.pick z) (D.fresh z)
  have h2 (z) : b z ∈ stdSimplex ℝ (I ⊕ T) := by
    refine ⟨?_,?_⟩
    · rintro (j|i)
      · exact D.nn z j
      · exact D.fnn z i
    · rw [Fintype.sum_sum_type]
      exact D.total z
  refine ⟨⟨fun i => ⟨f i,h1 i⟩,fun z => ⟨b z,h2 z⟩⟩,?_,rfl⟩
  have hm : (fun i g => q.w i * f i g) = W.w := by
    funext i g
    by_cases hi : q.w i = 0
    · have he := le_antisymm ((W.entry i g).trans_eq ((congrFun h i).trans hi)) (W.nn _ _)
      rw [hi,zero_mul,he]
    · simp [f,hi,mul_div_cancel₀]
  cases W
  simp only [joint,Joint.mk.injEq]
  exact hm
