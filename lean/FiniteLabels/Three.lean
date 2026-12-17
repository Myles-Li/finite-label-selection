import FiniteLabels.Quadratic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

noncomputable section
open Finset MeasureTheory
namespace FiniteLabels

def knots (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) : Grid 3 where
  len := ![a,b-a,1-b]
  nn j := by
    have h : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact ha
    · exact sub_nonneg.mpr hb
    · exact sub_nonneg.mpr hc
  total := by simp [Fin.sum_univ_succ]

lemma hi0 (a b ha hb hc) : (knots a b ha hb hc).hi 0 = a := by
  rw [Grid.join,Grid.first,zero_add]
  rfl

lemma hi1 (a b ha hb hc) : (knots a b ha hb hc).hi 1 = b := by
  rw [Grid.join,Grid.next_lo _ (i := 0) (by rfl),hi0]
  change a + (b-a) = b
  ring

lemma hi2 (P : Grid 3) : P.hi 2 = 1 := by
  change (∑ i ∈ Iic (⊤ : Fin 3), P.len i) = 1
  rw [Iic_top,P.total]

def pairLoss (a b x : ℝ) :=
  a^2-x^2+(a+b)*max (x-a) 0+(1-a)*max (x-b) 0

lemma first_pair {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    pairLoss a b x = a^2-x^2 := by
  simp [pairLoss,sub_nonpos.mpr hx,sub_nonpos.mpr (hx.trans hab)]

lemma middle_pair {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    pairLoss a b x = (x-a)*(b-x) := by
  rw [pairLoss,max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb)]; ring

lemma last_pair {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    pairLoss a b x = (x-b)*(1-x) := by
  rw [pairLoss,max_eq_left (sub_nonneg.mpr (hab.trans hx)),max_eq_left (sub_nonneg.mpr hx)]; ring

lemma knot_range (P : Grid 3) : 0 ≤ P.hi 0 ∧ P.hi 0 ≤ P.hi 1 ∧ P.hi 1 ≤ 1 :=
  ⟨(P.bounds 0).1.trans (P.bounds 0).2.1,
    (P.before (show (0:Fin 3) < 1 by decide)).trans (P.bounds 1).2.1,(P.bounds 1).2.2⟩

theorem loss_three (p : Space 3) {x : ℝ} (hx : x ∈ UnitI) :
    loss 2 p x = pairLoss ((asGrid p).hi 0) ((asGrid p).hi 1) x := by
  let P := asGrid p
  change P.profile 2 x - x^2 = pairLoss (P.hi 0) (P.hi 1) x
  have h := (knot_range P).2.1
  rcases le_total x (P.hi 0) with a|a
  · rw [first_pair h a,P.first_value (by decide : 2 ≠ 0) hx.1 a]
  rcases le_total x (P.hi 1) with b|b
  · have l : P.lo 1 = P.hi 0 := P.next_lo (by rfl)
    rw [middle_pair a b,two_cell P (show (1:Fin 3) ≠ 0 by decide) (l.trans_le a) b,l]
  · have l : P.lo 2 = P.hi 1 := P.next_lo (by rfl)
    rw [last_pair h b,two_cell P (show (2:Fin 3) ≠ 0 by decide) (l.trans_le b)
      (hx.2.trans_eq (hi2 P).symm),l,hi2]

theorem at_pair (a b ha hb hc) {x : ℝ} (hx : x ∈ UnitI) :
    loss 2 (asPoint (knots a b ha hb hc)) x = pairLoss a b x := by
  rw [loss_three _ hx]
  change pairLoss ((knots a b ha hb hc).hi 0) ((knots a b ha hb hc).hi 1) x = _
  rw [hi0,hi1]

/-- Section 6.3. Every real coordinate, including the endpoints. -/
theorem fair_curve (x : ℝ) (hx : x ∈ UnitI) :
    (pairLoss 0.14 0.525 x + pairLoss 0.24 0.685 x)/2 ≤ 6249/160000 := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_total x 0.14 with h|h
  · rw [first_pair (by norm_num : (0.14:ℝ) ≤ 0.525) h,
      first_pair (by norm_num : (0.24:ℝ) ≤ 0.685) (by linarith)]
    nlinarith [sq_nonneg x]
  rcases le_total x 0.24 with i|i
  · rw [middle_pair h (by linarith : x ≤ 0.525),first_pair (by norm_num) i]
    nlinarith [sq_nonneg (x - 0.16625)]
  rcases le_total x 0.525 with j|j
  · rw [middle_pair h j, middle_pair i (by linarith)]
    nlinarith [sq_nonneg (x - 0.3975)]
  rcases le_total x 0.685 with l|l
  · rw [last_pair (by norm_num) j,middle_pair i l]
    nlinarith [sq_nonneg (x - 0.6125)]
  · rw [last_pair (by norm_num) j,last_pair (by norm_num) l]
    nlinarith [sq_nonneg (x - 0.8025)]

def coin2 : Lottery (Fin 2) := ⟨fun _ => 1/2,by intro;norm_num,by simp⟩
def fairRules : Fin 2 → Grid 3 :=
  ![knots 0.14 0.525 (by norm_num) (by norm_num) (by norm_num),
    knots 0.24 0.685 (by norm_num) (by norm_num) (by norm_num)]

theorem fair_risk (x : ℝ) (hx : x ∈ UnitI) :
    risk 2 (atomic coin2 (fun i => asPoint (fairRules i))) x ≤ 6249/160000 := by
  unfold risk
  rw [atomic_integral]
  simp only [Fin.sum_univ_succ,fairRules,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Fin.succ_zero_eq_one,coin2]
  rw [at_pair _ _ _ _ _ hx,at_pair _ _ _ _ _ hx]
  linarith [fair_curve x hx]

/-- Both bounds refer to the original stochastic protocols. -/
theorem corollary_four :
    Minimax (Fin 2) 3 (1/25) false ∧
    ∃ r : ℝ, Minimax (Fin 2) 3 r true ∧ r ≤ 6249/160000 ∧ r < 1/25 := by
  have f := fixed_two_minimax 3
  norm_num at f
  obtain ⟨r,h⟩ := public_exists (k := 2) (m := 3) (by decide)
  have hr : r ≤ 6249/160000 := by
    by_contra! hc
    obtain ⟨x,hx,hz⟩ := h.2 (atomic coin2 (fun i => asPoint (fairRules i))) _ hc
    exact hz.not_ge (fair_risk x hx)
  exact ⟨f,r,public_minimax (by simpa using h),hr,by linarith⟩
