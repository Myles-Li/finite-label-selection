import FiniteLabels.Mixture

noncomputable section
open Finset
namespace FiniteLabels.Grid
variable {m : ℕ} (P : Grid m)

lemma next_lo {i j : Fin m} (h : j.val = i.val+1) : P.lo j = P.hi i := by
  have he : Iio j = Iic i := by
    ext a
    rw [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def,h]
    omega
  rw [lo,he,hi]

lemma telescopes (f : ℝ → ℝ) (j : Fin m) :
    ∑ i ∈ Iic j, (f (P.hi i) - f (P.lo i)) = f (P.hi j) - f 0 := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m => induction j using Fin.induction with
    | zero =>
      have he : Iic (0 : Fin (m+1)) = {0} := Iic_bot
      rw [he,sum_singleton,P.first]
    | succ j ih =>
      have he : Iio j.succ = Iic j.castSucc := by
        ext a
        simp only [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ]
        omega
      rw [← Iio_insert,sum_insert (by simp),he,ih,P.next_lo (i := j.castSucc) (by simp)]
      ring

lemma telescope_all (f : ℝ → ℝ) :
    ∑ i, (f (P.hi i) - f (P.lo i)) = f 1 - f 0 := by
  have : NeZero m := ⟨fun h => by subst m; simpa using P.total⟩
  simpa [hi,P.total] using P.telescopes f ⊤

/-- Length of cell j intercepted by the interval [0,x]. -/
def part (j : Fin m) (x : ℝ) := min (P.hi j) x - min (P.lo j) x

lemma part_zero (j : Fin m) : P.part j 0 = 0 := by
  have ⟨a,b,_⟩ := P.bounds j
  simp [part,min_eq_right a,min_eq_right (a.trans b)]

lemma part_one (j : Fin m) : P.part j 1 = P.len j := by
  have ⟨_,a,b⟩ := P.bounds j
  rw [part,min_eq_left b,min_eq_left (a.trans b),P.join]
  ring

lemma part_mono (j : Fin m) : Monotone (P.part j) := by
  intro x y h
  have hh := (P.bounds j).2.1
  unfold part
  rcases le_total y (P.lo j) with hy|hy
  · simp [min_eq_right (h.trans hy),min_eq_right hy,min_eq_right (hy.trans hh),
      min_eq_right ((h.trans hy).trans hh)]
  rcases le_total x (P.lo j) with hx|hx
  · rw [min_eq_right (hx.trans hh),min_eq_right hx,sub_self,min_eq_left hy]
    exact sub_nonneg.mpr (le_min hh hy)
  · rw [min_eq_left hx,min_eq_left (hx.trans h)]
    exact sub_le_sub (min_le_min_left _ h) le_rfl

lemma parts {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∑ j, P.part j x = x := by
  simpa [part,min_eq_right h1,min_eq_left h0] using P.telescope_all (fun a => min a x)

def integral (c : Fin m → ℝ) (x : ℝ) := ∑ i, P.part i x * c i

lemma integral_cell (c : Fin m → ℝ) {j : Fin m} {t x : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : x = (1-t)*P.lo j + t*P.hi j) :
    P.integral c x = (1-t)*(∑ i ∈ Iio j, P.len i*c i) +
      t*(∑ i ∈ Iic j, P.len i*c i) := by
  have h := (P.bounds j).2.1
  have hx : P.lo j ≤ x := by nlinarith
  have hy : x ≤ P.hi j := by nlinarith
  have trunc : P.integral c x = ∑ i ∈ Iic j, P.part i x * c i := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    have le := hy.trans (P.before (lt_of_not_ge (mt mem_Iic.mpr hi)))
    simp [part,min_eq_right le,min_eq_right (le.trans (P.bounds i).2.1)]
  have left : ∑ i ∈ Iio j, P.part i x * c i = ∑ i ∈ Iio j, P.len i * c i := by
    refine sum_congr rfl fun i hi => ?_
    have le := (P.before (mem_Iio.mp hi)).trans hx
    rw [part,min_eq_left le,min_eq_left ((P.bounds i).2.1.trans le),P.join]
    ring
  have mid : P.part j x = t * P.len j := by
    rw [part,min_eq_right hy,min_eq_left hx,he,P.join]; ring
  rw [trunc,← Iio_insert,sum_insert (by simp),sum_insert (by simp),left,mid]
  ring

/-- Joint mass of a token row in R and a label column in P. -/
def intersections {n : ℕ} (R : Grid n) (i : Fin n) (g : Fin m) :=
  P.part g (R.hi i) - P.part g (R.lo i)

variable {n : ℕ} (R : Grid n)
lemma overlap_nn (i g) : 0 ≤ P.intersections R i g :=
  sub_nonneg.mpr (P.part_mono g (R.bounds i).2.1)

lemma overlap_rows (i) : ∑ g, P.intersections R i g = R.len i := by
  have ⟨a,b,c⟩ := R.bounds i
  simp only [intersections,sum_sub_distrib,P.parts (a.trans b) c,P.parts a (b.trans c)]
  rw [R.join i]
  ring

lemma overlap_cols (g) : ∑ i, P.intersections R i g = P.len g := by
  rw [show (∑ i, P.intersections R i g) = _ from R.telescope_all (P.part g)]
  rw [P.part_one,P.part_zero,sub_zero]

lemma overlap_prefix (j g) : ∑ i ∈ Iic j, P.intersections R i g = P.part g (R.hi j) := by
  rw [show (∑ i ∈ Iic j, P.intersections R i g) = _ from R.telescopes (P.part g) j]
  rw [P.part_zero,sub_zero]
