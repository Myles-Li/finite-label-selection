import FiniteLabels.Allocation
import FiniteLabels.Highest

noncomputable section
open Finset
namespace FiniteLabels
variable {T Ω I J : Type} [Fintype T] [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] {m : ℕ}
variable (L : Lottery Ω) (P : Ω → Grid m) (H : Ω → Thinning m)
    (q p : Lottery T)

def rows (e : OrderingOf T) : Grid (Fintype.card T) where
  len i := q.w (e i)
  nn _ := q.nn _
  total := (Equiv.sum_comp e q.w).trans q.mass

def ordered (q : Lottery T) (P : Grid m) (e : OrderingOf T) (x : T) (g : Fin m) :=
  P.intersections (rows q e) (e.symm x) g

def coupling (q : Lottery T) (P : Grid m) (L : Lottery J) (E : J → OrderingOf T) :
    Joint T (Fin m) where
  w i g := ∑ a, L.w a * ordered q P (E a) i g
  nn _ _ := sum_nonneg fun a _ => mul_nonneg (L.nn _) (Grid.overlap_nn _ _ _ _)
  mass := by
    have eq (i : T) : (∑ g, ∑ a, L.w a * ordered q P (E a) i g) = q.w i := by
      rw [sum_comm]
      simp only [← mul_sum,ordered,Grid.overlap_rows,rows,Equiv.apply_symm_apply]
      rw [← sum_mul,L.mass,one_mul]
    simp only [eq,q.mass]

lemma coupling_row (R : Grid m) (A : Lottery J) (E : J → OrderingOf T) (x) :
    (coupling q R A E).q x = q.w x := by
  unfold Joint.q
  simp only [coupling]
  rw [sum_comm]
  simp only [← mul_sum,ordered,Grid.overlap_rows,rows,Equiv.apply_symm_apply]
  rw [← sum_mul,A.mass,one_mul]

lemma coupling_col (R : Grid m) (A : Lottery J) (E : J → OrderingOf T) :
    (coupling q R A E).Q = R.len := by
  funext g
  have eq (e : OrderingOf T) : ∑ x, ordered q R e x g = R.len g :=
    (Equiv.sum_comp e.symm (fun i => R.intersections (rows q e) i g)).trans
      (R.overlap_cols (rows q e) g)
  unfold Joint.Q
  simp only [coupling]
  rw [sum_comm]
  simp only [← mul_sum,eq,← sum_mul,A.mass,one_mul]

def meanRank (k : ℕ) (x : ℝ) :=
  ∑ o, L.w o * (P o).integral (slopes k (P o) (H o)) x

def charge (k : ℕ) (e : OrderingOf T) (i : T) :=
  ∑ o, L.w o * ∑ g, ordered q (P o) e i g * slopes k (P o) (H o) g

lemma charge_prefix (k : ℕ) (e : OrderingOf T) (j) :
    (∑ i ∈ Iic j, charge L P H q k e (e i)) =
      meanRank L P H k (∑ i ∈ Iic j, q.w (e i)) := by
  unfold charge meanRank
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← mul_sum,sum_comm]
  simp only [ordered,Equiv.symm_apply_apply,← sum_mul,Grid.overlap_prefix]
  rfl

lemma charge_total (k : ℕ) (e : OrderingOf T) :
    ∑ i, charge L P H q k e i = meanRank L P H k 1 := by
  have hn : NeZero (Fintype.card T) := by
    constructor
    intro hz
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp hz
    simpa using q.mass
  have h := charge_prefix L P H q k e ⊤
  rw [Iic_top,Equiv.sum_comp e,Equiv.sum_comp e,q.mass] at h
  exact h

variable [Nonempty I]

def realize (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Lottery J) (E : J → OrderingOf T) (r : Lottery T) :
    Protocol Ω T I m q.w where
  coin := L
  chan o := coupling q (P o) A E
  rule o := highest I (H o) r
  marg o := coupling_row q (P o) A E

def returned {q : T → ℝ} (U : Protocol Ω T I m q) (x : T) :=
  ∑ o, U.coin.w o * direct (U.chan o) (U.rule o) x

lemma mixture_charge (A : Lottery J) (E : J → OrderingOf T) (r : Lottery T) (i : T) :
    returned (realize L P H q I A E r) i =
      ∑ a, A.w a * charge L P H q (Fintype.card I) (E a) i := by
  simp only [returned,realize,direct_formula _ _ _ _ _ (coupling_col q _ A E),charge]
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  simp only [coupling,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun g _ => by ring

omit [Nonempty I] in
lemma return_total {q : T → ℝ} (U : Protocol Ω T I m q) :
    (∑ i, returned U i) = U.accept := by
  unfold returned Protocol.accept
  rw [sum_comm]
  simp only [mul_sum]

lemma out_formula (A : Lottery J) (E : J → OrderingOf T) (r : Lottery T) (i : T) :
    let U := realize L P H q I A E r
    U.out i = returned U i + U.missDirect * r.w i := by
  simp only [Protocol.out,realize,returned,Protocol.missDirect,fresh_formula,mul_add,
    sum_add_distrib,sum_mul,mul_assoc]

lemma residual (a : T → ℝ) (ha : ∀ i, a i ≤ p.w i) :
    ∃ r : Lottery T, ∀ i, a i + (1 - ∑ x, a x) * r.w i = p.w i := by
  let d := 1 - ∑ x, a x
  have tot : ∑ x, (p.w x - a x) = d := by rw [sum_sub_distrib,p.mass]
  have hd : 0 ≤ d := tot ▸ sum_nonneg (fun x _ => sub_nonneg.mpr (ha x))
  rcases hd.eq_or_lt with hz|hp
  · have h := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => p.w i - a i)
      (fun i _ => sub_nonneg.mpr (ha i))).mp (tot.trans hz.symm)
    refine ⟨p,fun i => ?_⟩
    change a i + d * p.w i = _
    rw [← hz,zero_mul,add_zero]
    exact (sub_eq_zero.mp (h i (mem_univ _))).symm
  · let r : Lottery T :=
      ⟨fun i => (p.w i - a i)/d, fun i => div_nonneg (sub_nonneg.mpr (ha i)) hp.le,
        by simp only [div_eq_mul_inv,← sum_mul,tot,mul_inv_cancel₀ hp.ne']⟩
    refine ⟨r,fun i => ?_⟩
    change a i + d * ((p.w i - a i)/d) = _
    rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]

/-- The allocation is performed at fixed public support. The ordered
couplings are averaged *inside* each joint table before iid sampling. -/
theorem realize_rank (cap : ∀ S : Finset T,
    meanRank L P H (Fintype.card I) (∑ i ∈ S, q.w i) ≤ ∑ i ∈ S, p.w i) :
    ∃ U : Protocol Ω T I m q.w, U.coin = L ∧ U.out = p.w ∧
      U.accept = meanRank L P H (Fintype.card I) 1 := by
  classical
  let k := Fintype.card I
  have hp (e : OrderingOf T) (j) :
      ∑ i ∈ Iic j, charge L P H q k e (e i) ≤ ∑ i ∈ Iic j, p.w (e i) := by
    rw [charge_prefix]
    have h := cap ((Iic j).image e)
    rw [sum_image e.injective.injOn,sum_image e.injective.injOn] at h
    exact h
  obtain ⟨J,inst,A,E,ha⟩ := allocate p.w _ hp
  let a (i) := ∑ u, A.w u * charge L P H q k (E u) i
  have ht : ∑ i, a i = meanRank L P H k 1 := by
    unfold a
    rw [sum_comm]
    simp_rw [← mul_sum,charge_total,← sum_mul,A.mass,one_mul]
  obtain ⟨r,hr⟩ := residual p a ha
  let U := realize L P H q I A E r
  have he : returned U = a := funext (mixture_charge L P H q A E r)
  have hA : U.accept = ∑ i, a i := by rw [← he,return_total]
  refine ⟨U,rfl,?_,hA.trans ht⟩
  funext i
  have hd : U.missDirect = 1 - ∑ i, a i := by linarith [U.total]
  exact (out_formula L P H q (I := I) A E r i).trans (by rw [he,hd,hr])
