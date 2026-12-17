import FiniteLabels.Minimax

open Finset MeasureTheory
noncomputable section
namespace FiniteLabels

variable {m : ℕ} [NeZero m]

lemma two_cell (P : Grid m) {j : Fin m} (hj : j ≠ 0) {x : ℝ}
    (hx : P.lo j ≤ x) (hu : x ≤ P.hi j) :
    P.profile 2 x - x^2 = (x-P.lo j)*(P.hi j-x) := by
  obtain ⟨t,ha,hb,he⟩ := P.weight (j := j) (x := x) ⟨hx,hu⟩
  rw [P.at_cell (by decide : 2 ≠ 0) ha hb he, Grid.chord,if_neg hj,he]
  ring

lemma two_peak (P : Grid m) (j : Fin m) :
    ∃ x ∈ UnitI, P.profile 2 x - x^2 =
      if j = 0 then (P.len j)^2 else (P.len j)^2/4 := by
  by_cases h : j = 0
  · subst j
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by
      rw [P.at_left (by decide : 2 ≠ 0),Grid.floorCost,P.join,P.first]
      simp⟩
  · have ⟨a,b,c⟩ := P.bounds j
    refine ⟨(P.lo j + P.hi j)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [two_cell P h (by linarith) (by linarith),if_neg h,P.join]; ring

def stepSize (m : ℕ) := 1 / (2*(m:ℝ)-1)
def quadLength (m : ℕ) [NeZero m] (j : Fin m) := if j = 0 then stepSize m else 2*stepSize m

lemma scale_pos (m : ℕ) [NeZero m] : 0 < 2*(m:ℝ)-1 := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  linarith

lemma step_pos (m : ℕ) [NeZero m] : 0 < stepSize m := one_div_pos.mpr (scale_pos m)

def equalGrid (m : ℕ) [NeZero m] : Grid m where
  len := quadLength m
  nn j := by have h := step_pos m; unfold quadLength;split <;> linarith
  total := by
    have h (j : Fin m) : quadLength m j = 2*stepSize m - if j=0 then stepSize m else 0 := by
      unfold quadLength;split <;> ring
    simp only [h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,if_true]
    calc
      _ = (2*(m:ℝ)-1)*stepSize m := by ring
      _ = 1 := mul_div_cancel₀ _ (scale_pos m).ne'

lemma quadratic_bound (P : Grid m) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ j, P.len j ≤ if j = 0 then a else 2*a)
    (x : ℝ) (hx : x ∈ UnitI) : P.profile 2 x - x^2 ≤ a^2 := by
  obtain ⟨j,hl,hr⟩ := P.cover hx.1 hx.2
  have hj := h j
  by_cases hz : j = 0
  · subst j
    rw [if_pos rfl] at hj
    rw [P.first_value (by decide : 2 ≠ 0) hx.1 hr,P.join,P.first,zero_add]
    nlinarith [P.nn 0,sq_nonneg x]
  · rw [if_neg hz] at hj
    rw [two_cell P hz hl hr,P.join]
    nlinarith [sq_nonneg (2*(x-P.lo j) - P.len j),P.nn j]

lemma long_cell (P : Grid m) : ∃ j, (equalGrid m).len j ≤ P.len j := by
  by_contra! h
  have hc := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  rw [P.total,(equalGrid m).total] at hc
  exact (lt_irrefl _ hc)

theorem fixed_two (m : ℕ) [NeZero m] : Game (loss (m := m) 2) ((stepSize m)^2) := by
  constructor
  · exact ⟨asPoint (equalGrid m),quadratic_bound (equalGrid m) _ (step_pos m).le (fun i => le_rfl)⟩
  intro p u hu
  let P := asGrid p
  obtain ⟨j,hj⟩ := long_cell P
  obtain ⟨x,hx,he⟩ := two_peak P j
  refine ⟨x,hx,hu.trans_le ?_⟩
  change (stepSize m)^2 ≤ P.profile 2 x - x^2
  rw [he]
  change quadLength m j ≤ P.len j at hj
  unfold quadLength at hj
  split at hj
  · next h => rw [if_pos h]; exact pow_le_pow_left₀ (step_pos _).le hj _
  · next h =>
    rw [if_neg h]
    nlinarith [step_pos m]

theorem fixed_two_minimax (m : ℕ) [NeZero m] :
    Minimax (Fin 2) m (1 / (2*(m:ℝ)-1)^2) false := by
  have h := fixed_two m
  simp only [stepSize,div_pow,one_pow] at h
  apply fixed_minimax
  simpa only [Fintype.card_fin] using h
