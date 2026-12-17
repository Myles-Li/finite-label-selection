import FiniteLabels.Tests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set MeasureTheory
namespace FiniteLabels.Asymptotic

variable {m n N : ℕ}

/-- Pad a finite set of prescribed right endpoints by duplication. -/
lemma makeGrid (S : Finset ℝ) (hs : ∀ x ∈ S, x ∈ UnitI) (h1 : 1 ∈ S) (hm : S.card ≤ m) :
    ∃ P : Grid m, S ⊆ marks P := by
  classical
  let : Nonempty (↥S) := ⟨⟨1,h1⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin m)
    (by simpa using hm)
  let g (i : Fin m) : ℝ := (Function.invFun e i).val
  let f := g ∘ (Tuple.sort g)
  have mon : Monotone f := Tuple.monotone_sort _
  have mem (i) : f i ∈ S := (Function.invFun e (Tuple.sort g i)).property
  have onto (y) (hy : y ∈ S) : ∃ i, f i = y := by
    obtain ⟨j,hj⟩ := Function.invFun_surjective e.injective (⟨y,hy⟩ : ↥S)
    obtain ⟨i,rfl⟩ := (Tuple.sort g).surjective j
    exact ⟨i,congrArg Subtype.val hj⟩
  cases m with
  | zero => exact (Fin.elim0 (onto 1 h1).choose)
  | succ k =>
    let w (j : Fin (k+1)) := if h : j.val = 0 then f j else f j - f ⟨j.val-1,by omega⟩
    have sums (j) : ∑ i ∈ Finset.Iic j, w i = f j := by
      induction j using Fin.induction with
      | zero =>
        change ∑ i ∈ Finset.Iic (⊥ : Fin (k+1)), w i = _
        rw [Finset.Iic_bot,Finset.sum_singleton]
        change w 0 = f 0
        simp [w]
      | succ j ih =>
        have he : Finset.Iio j.succ = Finset.Iic j.castSucc := by
          ext i
          simp only [Finset.mem_Iio,Finset.mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ]
          omega
        rw [← Finset.Iio_insert,Finset.sum_insert (by simp),he,ih]
        have e' : w j.succ = f j.succ - f j.castSucc := by
          unfold w;rw [dif_neg (by simp)]
          rfl
        rw [e',sub_add_cancel]
    have hnn (j) : 0 ≤ w j := by
      unfold w
      split
      · exact (hs _ (mem j)).1
      · exact sub_nonneg.mpr (mon (by rw [Fin.le_def];simp))
    have ht : ∑ j, w j = 1 := by
      have h := sums ⊤
      rw [Finset.Iic_top] at h
      obtain ⟨i,hi⟩ := onto 1 h1
      exact h.trans (le_antisymm (hs _ (mem _)).2 (hi.symm.trans_le (mon le_top)))
    refine ⟨⟨w,hnn,ht⟩,fun y hy => ?_⟩
    obtain ⟨i,hi⟩ := onto y hy
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(sums i).trans hi⟩

def saw (x : ℝ) := Int.fract x * (1-Int.fract x)

lemma saw_cont : Continuous saw :=
  ContinuousOn.comp_fract'' (f := fun x : ℝ => x*(1-x)) (by fun_prop) (by norm_num)

lemma saw_bound (x) : saw x ≤ 1/4 := by
  unfold saw; nlinarith [sq_nonneg (Int.fract x-1/2)]

lemma mean_saw (x : ℝ) : (∫ t in (0:ℝ)..1, saw (t+x)) = 1/6 := by
  have hp : Function.Periodic saw 1 := fun y => by simp [saw]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1,
    hp.intervalIntegral_add_eq x 0,zero_add]
  have he : EqOn saw (fun t => t*(1-t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · rw [h];simp [saw]
    · unfold saw;rw [Int.fract_eq_self.mpr ⟨ht.1,h⟩]
  rw [intervalIntegral.integral_congr he,Saddle.cubic 0 1 (-1) 0 1 _ (by intro;ring)]
  norm_num

/-- A translated lattice is clipped at the two ends of each block. -/
def mesh (a b h t : ℝ) :=
  insert a (insert b ((Finset.range ⌈(b-a)/h⌉₊).image fun (j : ℕ) =>
    min b (a+((j:ℝ)+1-t)*h)))

lemma mesh_size {a b h : ℝ} (ha : a ≤ b) (hh : 0 < h) (t : ℝ) :
    ((mesh a b h t).card:ℝ) ≤ (b-a)/h + 3 := by
  let S := ((Finset.range ⌈(b-a)/h⌉₊).image fun (j : ℕ) => min b (a+((j:ℝ)+1-t)*h))
  have hc : S.card ≤ ⌈(b-a)/h⌉₊ := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hn : (mesh a b h t).card ≤ ⌈(b-a)/h⌉₊+2 := by
    have he := Finset.card_insert_le a (insert b S)
    have he' := Finset.card_insert_le b S
    change (insert a (insert b S)).card ≤ _
    omega
  have hr : ((mesh a b h t).card:ℝ) ≤ (⌈(b-a)/h⌉₊:ℝ)+2 := by exact_mod_cast hn
  linarith [Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) hh.le)]

lemma mesh_range {a b h t : ℝ} (ha : a ≤ b) (hh : 0 < h) (ht : t ∈ UnitI) :
    ∀ x ∈ mesh a b h t, x ∈ Icc a b := by
  intro x hx
  simp only [mesh,Finset.mem_insert,Finset.mem_image] at hx
  rcases hx with rfl|rfl|⟨i,_,rfl⟩
  · exact ⟨le_rfl,ha⟩
  · exact ⟨ha,le_rfl⟩
  · exact ⟨le_min ha (le_add_of_nonneg_right (mul_nonneg
      (by linarith [ht.2,Nat.cast_nonneg (α := ℝ) i]) hh.le)),min_le_left _ _⟩

variable {a b t h x : ℝ}

lemma clipped (hab : a ≤ b) (hh : 0 < h) (ht : t ∈ UnitI) (j : ℤ) :
    max a (min b (a+((j:ℝ)-t)*h)) ∈ mesh a b h t := by
  rcases le_or_gt (a+((j:ℝ)-t)*h) a with l|l
  · rw [max_eq_left ((min_le_right _ _).trans l)]
    exact Finset.mem_insert_self _ _
  rcases le_or_gt b (a+((j:ℝ)-t)*h) with r|r
  · rw [min_eq_left r,max_eq_right hab]
    simp [mesh]
  have hj : (0:ℝ) < j := by
    have : 0 < (j:ℝ)-t := pos_of_mul_pos_left (by linarith : 0 < ((j:ℝ)-t)*h) hh.le
    linarith [ht.1]
  have h0 : 0 < j := by exact_mod_cast hj
  have he : ((j-1).toNat : ℝ)+1 = j := by exact_mod_cast (show ((j-1).toNat : ℤ)+1=j by omega)
  have hn : ((j-1).toNat : ℝ) < ⌈(b-a)/h⌉₊ := by
    have : (j:ℝ)-t < (b-a)/h := (lt_div_iff₀ hh).mpr (by linarith)
    linarith [ht.2,Nat.le_ceil ((b-a)/h)]
  rw [max_eq_right (le_min hab l.le)]
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(j-1).toNat,Finset.mem_range.mpr (by exact_mod_cast hn),?_⟩))
  rw [he]

lemma mesh_bracket (hh : 0 < h) (ht : t ∈ UnitI) (hx : x ∈ Icc a b) :
    ∃ u ∈ mesh a b h t, ∃ v ∈ mesh a b h t, u ≤ x ∧ x ≤ v ∧ v ≤ b ∧
      (x-u)*(v-x) ≤ h^2 * saw (t+(x-a)/h) := by
  let z := t+(x-a)/h
  have eq : a+((⌊z⌋:ℝ)-t)*h = x-Int.fract z*h := by
    have hz : (z-t)*h=x-a := by unfold z;rw [add_sub_cancel_left,div_mul_cancel₀ _ hh.ne']
    unfold Int.fract
    linarith only [hz]
  have eq' : a+(((⌊z⌋+1:ℤ):ℝ)-t)*h = x+(1-Int.fract z)*h := by
    push_cast;linarith only [eq]
  have h1 : x-Int.fract z*h ≤ x := sub_le_self _ (mul_nonneg (Int.fract_nonneg _) hh.le)
  have h2 : x ≤ x+(1-Int.fract z)*h := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (Int.fract_lt_one _).le) hh.le)
  have hu := clipped (hx.1.trans hx.2) hh ht ⌊z⌋
  have hv := clipped (hx.1.trans hx.2) hh ht (⌊z⌋+1)
  rw [eq,min_eq_right (h1.trans hx.2)] at hu
  rw [eq',max_eq_right (le_min (hx.1.trans hx.2) (hx.1.trans h2))] at hv
  refine ⟨_,hu,_,hv,max_le hx.1 h1,le_min hx.2 h2,min_le_left _ _,?_⟩
  refine (mul_le_mul (sub_le_sub le_rfl (le_max_right _ _))
    (sub_le_sub (min_le_right _ _) le_rfl) (sub_nonneg.mpr (le_min hx.2 h2))
    (sub_nonneg.mpr h1)).trans_eq ?_
  change _ = h^2*saw z
  unfold saw;ring
