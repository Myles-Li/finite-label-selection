import FiniteLabels.Repeat

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
open Transport

variable {T : Type} [Fintype T] [DecidableEq T] (Q : Source T) (H : Finset T)

def utility (A : Finset T) (r : Lottery T) := ∑ i ∈ A, r.w i

omit [DecidableEq T] in
lemma range_utility (A : Finset T) (r : Lottery T) : utility A r ∈ UnitI :=
  subset_range r A

omit [DecidableEq T] in
lemma utility_mono {A B : Finset T} (h : A ⊆ B) (r : Lottery T) : utility A r ≤ utility B r :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => r.nn i

omit [DecidableEq T] in
lemma utility_mix {X : Type} [Fintype X] (A : Finset T) (μ : Lottery X) (D : X → Lottery T) :
    utility A (μ.mix D) = μ.mean fun x => utility A (D x) :=
  (μ.mean_sum (fun x => (D x).w) A).symm

def observe (D : Three T → Lottery T) (u : Three T) := (Q.project H u).mix D

def actual (D : Three T → Lottery T) := hits Q.original members (observe Q H D)
def auxiliary (D : Three T → Lottery T) := hits (Q.law H) members D

lemma output (D : Three T → Lottery T) (i : T) :
    load Q.original (observe Q H D) i = load (Q.law H) D i :=
  Q.projection H (fun v => (D v).w i)

lemma actual_formula (D : Three T → Lottery T) :
    actual Q H D = Q.original.mean fun u =>
      (Q.project H u).mean (fun v => utility (members u) (D v)) := by
  change Q.original.mean (fun u => utility (members u) ((Q.project H u).mix D)) = _
  simp_rw [utility_mix]

lemma actual_ge (D : Three T → Lottery T) : auxiliary Q H D ≤ actual Q H D := by
  change (Q.law H).mean (fun v => utility (members v) (D v)) ≤ _
  rw [← Q.projection,actual_formula]
  apply Lottery.mean_mono
  intro u
  rw [← sub_nonpos,← Lottery.mean_sub]
  exact Q.subset_project H u _ fun v hv => sub_nonpos.mpr (utility_mono hv (D v))

variable {Q H} {δ : ℝ}

lemma actual_le (hb : Q.Bounded H δ) (hd : 0 ≤ δ) (D : Three T → Lottery T) :
    actual Q H D ≤ auxiliary Q H D + 3*δ := by
  let f (v : Three T) := utility (members v) (D v)
  change actual Q H D ≤ (Q.law H).mean f + 3*δ
  rw [← Q.projection,actual_formula,← sub_le_iff_le_add,← Q.original.mean_const (3*δ),
    ← Lottery.mean_sub]
  have row (x y z : T) (hy : y ≠ x) :
      (Q.project H ![x,y,z]).mean (fun v => utility (members ![x,y,z]) (D v)) - 3*δ ≤
      (Q.project H ![x,y,z]).mean f := by
    let g (v) := 1-utility (members ![x,y,z]) (D v)+f v
    have hh : ∀ v, min 1 (g v) ∈ UnitI := fun v => ⟨le_min zero_le_one
      (add_nonneg (sub_nonneg.mpr (range_utility _ _).2) (range_utility _ _).1),min_le_left _ _⟩
    have c := Source.compare_row hb hd x y z hy _ hh
    have e : min 1 (g ![x,y,z]) = 1 := by simp [g,f]
    have ub := (Q.project H ![x,y,z]).mean_mono (fun v => min_le_right (1:ℝ) (g v))
    unfold g at ub
    rw [Lottery.mean_add,Lottery.mean_sub,Lottery.mean_const] at ub
    rw [e] at c
    linarith
  rw [Source.orig_mean,Source.orig_mean]
  refine Lottery.mean_mono _ fun x => sum_le_sum fun y _ => ?_
  rcases ((Q.draw {x} (by simp)).nn y).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (Lottery.mean_mono _ fun z =>
      row x y z (fun hh => Q.fresh _ _ y e (mem_singleton.mpr hh))) e.le

theorem transfer_cut (hb : Q.Bounded H δ) (hd : 0 ≤ δ) (p : Lottery T)
    (F : Three T → Lottery T) (hv : Valid Q.original p F) (S : Finset T) :
    confined (Q.law H) members S ≤ 1-hits Q.original members F+3*δ + ∑ i ∈ S, p.w i := by
  let f (v : Three T) := if members v ⊆ S then (0:ℝ) else 1
  have hh (v) : f v ∈ UnitI := by unfold f;split <;> constructor <;> norm_num
  have he (μ : Lottery (Three T)) : μ.mean f + confined μ members S = 1 := by
    rw [Lottery.mean,confined,← sum_add_distrib,← μ.mass]
    refine sum_congr rfl fun v _ => ?_
    unfold f;split <;> simp
  linarith only [Source.compare hb hd f hh,he Q.original,he (Q.law H),
    cut Q.original members p F hv S]
