import FiniteLabels.Channel

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
open Transport
variable {G T : Type} [Fintype G] [Fintype T] [DecidableEq G] [DecidableEq T]

def index (z : Three G) (g : G) : Fin 3 :=
  if h : g ∈ members z then ((mem_members z g).mp h).choose else 0

omit [Fintype G] in
lemma correct (z : Three G) (g : G) (hg : g ∈ members z) :
    z (index z g) = g := by
  rw [index,dif_pos hg]
  exact ((mem_members z g).mp hg).choose_spec

def chooseMove (z : Three G) (r : Lottery T) : Option G → Lottery (Move T)
  | none => r.send Sum.inr
  | some g => Lottery.pure (.inl (index z g))

def follow (A : Selection (offer (members (X := G) (I := Fin 3)))) (r : Lottery T)
    (z : Three G) := (A.row z).mix (chooseMove z r)

variable (A : Selection (offer (members (X := G) (I := Fin 3)))) (r : Lottery T)
    (R : T → Lottery G)

lemma output_w (v : Three T) (z : Three G) (i : T) :
    ((follow A r z).send (result v)).w i =
      (A.row z).w none * r.w i +
        ∑ g, (A.row z).w (some g) * (if v (index z g) = i then 1 else 0) := by
  let f (a : Move T) := (Lottery.pure (result v a)).w i
  change (follow A r z).mean f = _
  rw [follow,Lottery.mix_mean,Lottery.mean,Fintype.sum_option]
  simp only [chooseMove,Lottery.send_mean,Lottery.pure_mean]
  have eq (x : T) : (Lottery.pure x).w i = if x = i then 1 else 0 := by
    by_cases h : x = i <;> simp [Lottery.pure,h]
  have hw : r.mean (fun x => f (.inr x)) = r.w i := by
    change (∑ x, r.w x*(Lottery.pure x).w i) = _
    simp only [eq,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  rw [hw]
  congr 1
  exact sum_congr rfl fun g _ => congrArg ((A.row z).w (some g) * ·) (eq _)

lemma hit_row (v : Three T) (z : Three G) :
    1-(A.row z).w none ≤ utility (members v) ((follow A r z).send (result v)) := by
  have ht := (A.row z).mass
  rw [Fintype.sum_option] at ht
  unfold utility
  simp_rw [output_w]
  rw [sum_add_distrib,sum_comm (s := members v) (t := univ)]
  have he (g : G) :
      (∑ i ∈ members v, (A.row z).w (some g) * (if v (index z g) = i then 1 else 0)) =
        (A.row z).w (some g) := by
    simp [mul_ite,(mem_members _ _).mpr (show ∃ j, v j = v (index z g) from ⟨_,rfl⟩)]
  simp_rw [he]
  linarith [sum_nonneg (s := members v) (f := fun i => (A.row z).w none*r.w i)
    (fun i _ => mul_nonneg ((A.row z).nn _) (r.nn _))]

lemma hit_select (μ : Lottery (Three T)) :
    1 - load (visible μ R) A.row none ≤ hits μ members (decode R (follow A r)) := by
  change 1-(visible μ R).mean (fun z => (A.row z).w none) ≤
    μ.mean fun v => utility (members v) (decode R (follow A r) v)
  unfold visible
  rw [Lottery.mix_mean,← μ.mean_const 1,← Lottery.mean_sub]
  refine μ.mean_mono fun v => ?_
  rw [decode,utility_mix,← (marks R v).mean_const 1,← Lottery.mean_sub]
  exact Lottery.mean_mono _ (hit_row A r v)

variable {R} (Q : Source T) {H : Finset T} {b : G → Option T}

lemma selected (hc : compatible H b R) (z : Three G) (g : G) (i : T) :
    ∑ v, (Q.law H).w v * (marks R v).w z *
      ((A.row z).w (some g) * (if v (index z g) = i then 1 else 0)) =
    ((visible (Q.law H) R).w z * (A.row z).w (some g)) * post (table Q.q R) g i := by
  by_cases hg : g ∈ members z
  · have he := posterior Q hc z (index z g) i
    rw [correct z g hg] at he
    convert congrArg ((A.row z).w (some g) * ·) he using 1
    · rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      split <;> ring
    · ring
  · have hz := A.valid z (some g) (by simp [offer,hg])
    simp [hz]

lemma direct_mass (hc : compatible H b R) (i : T) :
    load (Q.law H) (decode R (follow A r)) i =
      load (visible (Q.law H) R) A.row none * r.w i +
      ∑ g, load (visible (Q.law H) R) A.row (some g) * post (table Q.q R) g i := by
  let μ := Q.law H
  let ν := visible μ R
  have hz (z : Three G) :
      ∑ v, μ.w v * ((marks R v).w z * ((follow A r z).send (result v)).w i) =
      ν.w z*(A.row z).w none*r.w i +
      ∑ g, (ν.w z*(A.row z).w (some g))*post (table Q.q R) g i := by
    simp_rw [output_w]
    simp only [← mul_assoc,mul_add,mul_sum,sum_add_distrib]
    congr 1
    · rw [← sum_mul,← sum_mul];rfl
    · rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      simpa only [mul_assoc] using selected A Q hc z g i
  change (∑ v, μ.w v * ∑ z, (marks R v).w z * ((follow A r z).send (result v)).w i) = _
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [hz]
  rw [sum_add_distrib,← sum_mul,sum_comm]
  simp only [← sum_mul]
  rfl

theorem implement (hc : compatible H b R) (p : Lottery T)
    (hcap : ∀ i, (∑ g, load (visible (Q.law H) R) A.row (some g) *
      post (table Q.q R) g i) ≤ p.w i) :
    ∃ r : Lottery T, Valid (Q.law H) p (decode R (follow A r)) ∧
      1-load (visible (Q.law H) R) A.row none ≤ actual Q H (decode R (follow A r)) := by
  obtain ⟨r,hr⟩ := residual p _ hcap
  refine ⟨r,fun i => ?_,(hit_select A r R _).trans (actual_ge Q H _)⟩
  rw [direct_mass A r Q hc,add_comm]
  have he : (∑ i, load (Q.law H) (decode R (follow A r)) i) = 1 := total _ _
  simp_rw [direct_mass A r Q hc] at he
  rw [sum_add_distrib,← mul_sum,r.mass,mul_one] at he
  rw [eq_sub_of_add_eq he]
  exact hr i
