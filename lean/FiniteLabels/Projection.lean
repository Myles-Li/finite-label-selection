import FiniteLabels.Draws

noncomputable section
open Finset
namespace FiniteLabels.Successive
variable {T : Type} [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
lemma eta (u : Three T) : ![u 0,u 1,u 2] = u := by
  funext i
  fin_cases i <;> rfl

namespace Source
variable (Q : Source T) (H : Finset T)

def firstDraw (H : Finset T) (x : T) :=
  Q.draw ({x} ∩ H) ((card_le_card inter_subset_left).trans (by simp))

def nextDraw (H : Finset T) (x y : T) :=
  Q.draw ({x,y} ∩ H) ((card_le_card inter_subset_left).trans (small x y))

/-- Remove only observed heavy tokens. H = univ gives successive sampling. -/
def law : Lottery (Three T) :=
  Q.q.mix fun x => (Q.firstDraw H x).mix fun y =>
    (Q.nextDraw H x y).send fun z => ![x,y,z]

lemma law_mean (f : Three T → ℝ) :
    (Q.law H).mean f = Q.q.mean fun x => (Q.firstDraw H x).mean fun y =>
      (Q.nextDraw H x y).mean fun z => f ![x,y,z] := by
  simp only [law,Lottery.mix_mean,Lottery.send_mean]

def original := Q.law univ

lemma orig_mean (f : Three T → ℝ) :
    Q.original.mean f = Q.q.mean fun x => (Q.draw {x} (by simp)).mean fun y =>
      (Q.draw {x,y} (small x y)).mean fun z => f ![x,y,z] := by
  simp only [original,law_mean,firstDraw,nextDraw,inter_univ]

def project (u : Three T) : Lottery (Three T) :=
  (Q.step H {u 0} (by simp) (u 1)).mix fun i =>
    (Q.step H {u 0,i} (small _ _) (if i = u 0 then u 1 else u 2)).send fun j =>
      ![u 0,i,j]

lemma project_mean (x y z : T) (f : Three T → ℝ) :
    (Q.project H ![x,y,z]).mean f =
      Q.consume H {x} * (Q.step H {x,y} (small _ _) (if y = x then y else z)).mean
        (fun j => f ![x,y,j]) +
      Q.repeatMass H {x} x * (Q.step H {x} (by simp) y).mean (fun j => f ![x,x,j]) := by
  simp only [project,Lottery.mix_mean,Lottery.send_mean,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  rw [step_mean]
  rw [sum_eq_single x]
  · simp
  · intro i _ hi
    simp [repeatMass,hi]
  · simp

lemma after_two (x y : T) (hy : y ≠ x) (f : Three T → ℝ) :
    (Q.draw {x,y} (small x y)).mean (fun z => (Q.project H ![x,y,z]).mean f) =
      Q.consume H {x} * (Q.nextDraw H x y).mean (fun j => f ![x,y,j]) +
      Q.repeatMass H {x} x * (Q.step H {x} (by simp) y).mean (fun j => f ![x,x,j]) := by
  simp only [project_mean,if_neg hy,Lottery.mean_add,Lottery.mean_const,Lottery.scale,
    nextDraw,step_avg]

lemma after_one (x : T) (f : Three T → ℝ) :
    (Q.draw {x} (by simp)).mean (fun y => (Q.draw {x,y} (small x y)).mean
      (fun z => (Q.project H ![x,y,z]).mean f)) =
    (Q.firstDraw H x).mean fun i => (Q.nextDraw H x i).mean fun j => f ![x,i,j] := by
  let F (i : T) := (Q.nextDraw H x i).mean fun j => f ![x,i,j]
  have hh := Q.next H {x} (by simp) F
  rw [sum_eq_single x (fun i _ hi => by simp [repeatMass,hi]) (by simp)] at hh
  refine Eq.trans ((Q.draw {x} (by simp)).mean_eq
    (g := fun y => Q.consume H {x} * F y + Q.repeatMass H {x} x *
      (Q.step H {x} (by simp) y).mean (fun j => f ![x,x,j])) ?_) ?_
  · intro y hy
    exact Q.after_two H x y (fun h => Q.fresh _ _ y hy (mem_singleton.mpr h)) f
  · rw [Lottery.mean_add,Lottery.scale,Lottery.scale,step_avg]
    have he : F x = (Q.firstDraw H x).mean fun j => f ![x,x,j] := by
      simp only [F,nextDraw,firstDraw,insert_eq_of_mem (mem_singleton_self x)]
    rw [he] at hh
    exact hh.symm

/-- Equality for arbitrary tests proves the exact marginal of the
projection, including the branch that consumes only one original token. -/
theorem projection (f : Three T → ℝ) :
    Q.original.mean (fun u => (Q.project H u).mean f) = (Q.law H).mean f := by
  simp only [orig_mean,law_mean,after_one]
