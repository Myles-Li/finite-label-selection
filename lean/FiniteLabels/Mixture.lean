import FiniteLabels.Profile

/-! A public seed selects both the encoder and the action before any proposal.
Only the output after averaging has to match the target. -/
noncomputable section
open Finset
namespace FiniteLabels

structure Lottery (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ o, 0 ≤ w o
  mass : ∑ o, w o = 1

variable {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]
variable {m : ℕ} [NeZero m]

structure Protocol (Ω T I : Type) (m : ℕ) [Fintype Ω] [Fintype T] [Fintype I]
    (q : T → ℝ) where
  coin : Lottery Ω
  chan : Ω → Joint T (Fin m)
  rule : Ω → Action T (Fin m) I
  marg : ∀ o i, (chan o).q i = q i

namespace Protocol
variable {q : T → ℝ} (P : Protocol Ω T I m q)

def accept := ∑ o, P.coin.w o * ∑ i, direct (P.chan o) (P.rule o) i
def missDirect := ∑ o, P.coin.w o * refuse (P.chan o) (P.rule o)
def hit := P.accept + ∑ o, P.coin.w o * coincidence (P.chan o) (P.rule o)
def out (i) := ∑ o, P.coin.w o *
  (direct (P.chan o) (P.rule o) i + fallback (P.chan o) (P.rule o) i)
def grids (o) := induced (P.chan o) (P.rule o)

omit [NeZero m] in
lemma total : P.accept + P.missDirect = 1 := by
  unfold accept missDirect
  rw [← sum_add_distrib]
  simp_rw [← mul_add, balance, mul_one]
  exact P.coin.mass

omit [NeZero m] in
lemma output_total : ∑ i, P.out i = 1 := by
  unfold out
  rw [sum_comm]
  simp_rw [← mul_sum,output_mass,mul_one]
  exact P.coin.mass

omit [NeZero m] in
lemma accept_le_hit : P.accept ≤ P.hit := by
  classical
  refine le_add_of_nonneg_right (sum_nonneg fun o _ => mul_nonneg (P.coin.nn _) ?_)
  refine sum_nonneg fun z _ => sum_nonneg fun x _ => mul_nonneg ((P.rule o).fnn z x) ?_
  refine sum_nonneg fun xs _ => ?_
  split
  · exact lists_nn _ _ _
  · exact le_rfl

omit [NeZero m] in
theorem hit_cap {δ : ℝ} (hδ : 0 ≤ δ) (hq : ∀ i, q i ≤ δ) :
    P.hit ≤ P.accept + Fintype.card I * (m : ℝ) * δ := by
  unfold hit
  apply add_le_add_right
  calc
    _ ≤ ∑ o, P.coin.w o * (Fintype.card I * (m : ℝ) * δ) := by
      refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (P.coin.nn _)
      simpa using guessing (P.chan o) (P.rule o) hδ (fun i => (P.marg o i).trans_le (hq i))
    _ = _ := by rw [← sum_mul, P.coin.mass, one_mul]

omit [NeZero m] in
lemma excluded {i} (hz : P.out i = 0) {o} (ho : P.coin.w o ≠ 0) :
    direct (P.chan o) (P.rule o) i = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun a => P.coin.w a *
      (direct (P.chan a) (P.rule a) i + fallback (P.chan a) (P.rule a) i))
      (fun a _ => mul_nonneg (P.coin.nn a) (add_nonneg (picked_nn _ _ _) (fallback_nn _ _ _)))).mp hz
  have hzero := (mul_eq_zero.mp (h o (mem_univ o))).resolve_left ho
  linarith [picked_nn (P.chan o) (P.rule o) i, fallback_nn (P.chan o) (P.rule o) i]

/-- Every public protocol with average output zero at i induces one law of grids.
No per-seed constraint on the other target masses is used. -/
theorem necessary_avg {i} (hq : 0 < q i) (hz : P.out i = 0)
    (S : Finset T) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hs : x ≤ ∑ a ∈ S, q a) :
    ∑ o, P.coin.w o * (P.grids o).profile (Fintype.card I) x ≤
      (∑ a ∈ S, P.out a) + P.missDirect := by
  unfold out missDirect
  conv_rhs => lhs; rw [sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add]
  by_cases ho : P.coin.w o = 0
  · simp [ho]
  apply mul_le_mul_of_nonneg_left _ (P.coin.nn o)
  have h := necessary (P.chan o) (P.rule o) (hq.trans_eq (P.marg o i).symm)
    (P.excluded hz ho) S h0 h1 (by simpa only [P.marg] using hs)
  refine h.trans (add_le_add_left (sum_le_sum fun a _ => ?_) _)
  exact le_add_of_nonneg_right (fallback_nn _ _ _)

end Protocol
