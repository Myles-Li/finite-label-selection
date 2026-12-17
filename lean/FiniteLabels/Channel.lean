import FiniteLabels.Light

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
open Transport

variable {T G : Type} [Fintype T] [Fintype G] [DecidableEq T] [DecidableEq G]

abbrev Move (T : Type) := Fin 3 ⊕ T
abbrev Msg (T : Type) (m : ℕ) := T ⊕ Fin m
abbrev Policy (T : Type) [Fintype T] (m : ℕ) :=
  (T → Simplex (Fin m)) × (Three (Msg T m) → Simplex (Move T))

def row {X : Type} [Fintype X] (a : Simplex X) : Lottery X := ⟨a.1,a.2.1,a.2.2⟩
def point {X : Type} [Fintype X] (a : Lottery X) : Simplex X := ⟨a.w,a.nn,a.mass⟩

def marks (R : T → Lottery G) (v : Three T) := Lottery.prodRows (R ∘ v)

def result (v : Three T) : Move T → T := Sum.elim v id

def decode (R : T → Lottery G) (D : Three G → Lottery (Move T)) (v : Three T) :=
  (marks R v).mix fun z => (D z).send (result v)

variable {m : ℕ} (H : Finset T)

def encode (L : T → Lottery (Fin m)) (i : T) : Lottery (Msg T m) :=
  if i ∈ H then Lottery.pure (.inl i) else (L i).send Sum.inr

def run (P : Policy T m) := decode (encode H (row ∘ P.1)) (row ∘ P.2)

def table (q : Lottery T) (R : T → Lottery G) : Joint T G where
  w i j := q.w i*(R i).w j
  nn _ _ := mul_nonneg (q.nn _) ((R _).nn _)
  mass := by simp [← mul_sum,Lottery.mass]

def visible (μ : Lottery (Three T)) (R : T → Lottery G) := μ.mix (marks R)

def compatible (b : G → Option T) (R : T → Lottery G) :=
  ∀ i j, (R i).w j ≠ 0 → b j = mask H i

variable {H} (Q : Source T) {b : G → Option T} {R : T → Lottery G}

omit [DecidableEq G] in
lemma marked (hc : compatible H b R) (v : Three T) (z : Three G) :
    (Q.law H).w v * (marks R v).w z =
      Q.tilt (b ∘ z) * lists (table Q.q R) z v := by
  have he : lists (table Q.q R) z v = (∏ i, Q.q.w (v i)) * (marks R v).w z := by
    simp only [lists,table,prod_mul_distrib,marks,Lottery.prodRows,Function.comp_apply]
  rw [Q.tilted,he,mul_assoc]
  by_cases h : (marks R v).w z = 0
  · simp [h]
  have hb : b ∘ z = mask H ∘ v := by
    funext i
    exact hc _ _ (fun e => h (prod_eq_zero (f := fun j => (R (v j)).w (z j)) (mem_univ i) e))
  rw [hb]

omit [DecidableEq G] in
lemma visible_w (hc : compatible H b R) (z : Three G) :
    (visible (Q.law H) R).w z =
      Q.tilt (b ∘ z) * ∏ i, (table Q.q R).Q (z i) := by
  change (∑ v, (Q.law H).w v * (marks R v).w z) = _
  simp only [marked Q hc,← mul_sum,lists_sum,seen]

def post (W : Joint T G) (g : G) (i : T) := W.w i g / W.Q g

omit [DecidableEq G] in
lemma posterior (hc : compatible H b R) (z : Three G) (j : Fin 3) (i : T) :
    (∑ v, if v j = i then (Q.law H).w v * (marks R v).w z else 0) =
      (visible (Q.law H) R).w z * post (table Q.q R) (z j) i := by
  let W := table Q.q R
  have he : W.Q (z j) * post W (z j) i = W.w i (z j) := by
    rcases (W.Qnn (z j)).eq_or_lt with h|h
    · have hh : W.w i (z j) ≤ W.Q (z j) :=
        single_le_sum (f := fun x => W.w x (z j)) (fun _ _ => W.nn _ _) (mem_univ _)
      rw [← h,zero_mul];linarith [W.nn i (z j)]
    · exact mul_div_cancel₀ _ h.ne'
  have ht : (visible (Q.law H) R).w z = Q.tilt (b ∘ z) * seen W z := visible_w Q hc z
  rw [ht,← rest_mul W z j]
  have hh (v : Three T) : (if v j = i then (Q.law H).w v * (marks R v).w z else 0) =
      Q.tilt (b ∘ z) * (if v j = i then lists W z v else 0) := by
    rw [marked Q hc];split;exact rfl;exact (mul_zero _).symm
  have hh' : (∑ v, if v j = i then lists W z v else 0) = W.w i (z j)*rest W z j := by
    refine Eq.trans ?_ (one_coordinate W z j i)
    exact sum_congr rfl fun v _ => by by_cases h : v j = i <;> simp [h]
  simp only [hh,← mul_sum,hh']
  change _ = _ * post W (z j) i
  rw [← he];ring
