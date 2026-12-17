import FiniteLabels.Realization

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Transport
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  (μ : Lottery X) (A : X → Finset Y)

/-- Each row offers a finite set of options. The test is the probability
that every option in a row belongs to S. -/
def confined (S : Finset Y) := ∑ x, if A x ⊆ S then μ.w x else 0

structure Selection (A : X → Finset Y) where
  row : X → Lottery Y
  valid : ∀ x i, i ∉ A x → (row x).w i = 0

def load (D : X → Lottery Y) (i : Y) := ∑ x, μ.w x * (D x).w i

omit [DecidableEq Y] in
lemma total (D : X → Lottery Y) : ∑ i, load μ D i = 1 := by
  unfold load
  rw [sum_comm]
  simp only [← mul_sum,Lottery.mass,mul_one]

/-- Fractional Hall theorem with real capacities. For every order, pick
the last available option and then mix orders by finite separation. -/
theorem hall (ne : ∀ x, (A x).Nonempty) (p : Y → ℝ)
    (h : ∀ S, confined μ A S ≤ ∑ i ∈ S, p i) :
    ∃ D : Selection A, ∀ i, load μ D.row i ≤ p i := by
  choose last hlast hm using fun (e : OrderingOf Y) (x : X) =>
    exists_max_image (A x) e.symm (ne x)
  let v (e : OrderingOf Y) (i : Y) := ∑ x, if last e x = i then μ.w x else 0
  have pref (e : OrderingOf Y) (j : Fin (Fintype.card Y)) :
      ∑ i ∈ Iic j, v e (e i) ≤ ∑ i ∈ Iic j, p (e i) := by
    have hh := h ((Iic j).image e)
    rw [sum_image e.injective.injOn] at hh
    refine le_trans (le_of_eq ?_) hh
    unfold v confined
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have he : A x ⊆ (Iic j).image e ↔ e.symm (last e x) ∈ Iic j := by
      constructor
      · intro sub
        obtain ⟨i,hi,ei⟩ := mem_image.mp (sub (hlast e x))
        rw [← ei,Equiv.symm_apply_apply];exact hi
      · intro hj y hy
        exact mem_image.mpr ⟨e.symm y,mem_Iic.mpr ((hm e x y hy).trans (mem_Iic.mp hj)),
          e.apply_symm_apply _⟩
    simp only [he,← Equiv.symm_apply_eq,sum_ite_eq]
  obtain ⟨J,inst,L,E,hle⟩ := allocate p v pref
  let w (x : X) (i : Y) := ∑ a, if last (E a) x = i then L.w a else 0
  have hw (x i) : 0 ≤ w x i := sum_nonneg fun a _ => by split;exact L.nn _;exact le_rfl
  have ht (x) : ∑ i, w x i = 1 := by
    unfold w
    rw [sum_comm]
    simp [L.mass]
  have hz (x i) (hi : i ∉ A x) : w x i = 0 :=
    sum_eq_zero fun a _ => if_neg (fun (he : last (E a) x = i) => hi (he ▸ hlast (E a) x))
  refine ⟨⟨fun x => ⟨w x,hw x,ht x⟩,hz⟩,fun i => le_trans (le_of_eq ?_) (hle i)⟩
  change (∑ x, μ.w x * w x i) = _
  unfold w v
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

def offer (x : X) : Finset (Option Y) := insert none ((A x).image some)

def capacity (p : Y → ℝ) (d : ℝ) : Option Y → ℝ
  | none => d
  | some i => p i

theorem select (p : Y → ℝ) (hp : ∀ i, 0 ≤ p i) (d : ℝ)
    (h : ∀ S, confined μ A S ≤ d + ∑ i ∈ S, p i) :
    ∃ D : Selection (offer A), load μ D.row none ≤ d ∧
      ∀ i, load μ D.row (some i) ≤ p i := by
  have aux (B : Finset (Option Y)) :
      confined μ (offer A) B ≤ ∑ i ∈ B, capacity p d i := by
    rw [← inter_univ B]
    rw [inter_comm,← sum_ite_mem,Fintype.sum_option,univ_inter]
    by_cases hn : none ∈ B
    · let S := univ.filter fun i => some i ∈ B
      have he (x) : offer A x ⊆ B ↔ A x ⊆ S := by
        simp [offer,hn,S,subset_iff]
      simpa only [confined,he,if_pos hn,capacity,S,sum_filter] using h S
    · have he (x) : ¬ offer A x ⊆ B := fun sub => hn (sub (mem_insert_self _ _))
      simp only [confined,he,hn,if_false,sum_const_zero,zero_add,capacity]
      exact sum_nonneg fun i _ => by split;exact hp i;exact le_rfl
  obtain ⟨D,hD⟩ := hall μ (offer A) (fun _ => insert_nonempty _ _) _ aux
  exact ⟨D,hD none,fun i => hD (some i)⟩

def hits (D : X → Lottery Y) := ∑ x, μ.w x * ∑ i ∈ A x, (D x).w i

def Valid (p : Lottery Y) (D : X → Lottery Y) := ∀ i, load μ D i = p.w i

lemma cut (p : Lottery Y) (D : X → Lottery Y) (h : Valid μ p D) (S : Finset Y) :
    hits μ A D + confined μ A S ≤ 1 + ∑ i ∈ S, p.w i := by
  unfold Valid at h
  simp_rw [← h]
  unfold hits confined load
  rw [sum_comm (s := S),← μ.mass,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  by_cases hs : A x ⊆ S
  · rw [if_pos hs,add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (D x).nn _) (μ.nn x)) _
  · rw [if_neg hs,add_zero]
    exact le_trans (mul_le_of_le_one_right (μ.nn x)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (D x).nn _).trans_eq
        (D x).mass)) (le_add_of_nonneg_right (mul_nonneg (μ.nn _) (sum_nonneg fun _ _ => (D x).nn _)))

omit [DecidableEq Y] in
lemma load_nn (D : X → Lottery Y) (i : Y) : 0 ≤ load μ D i :=
  sum_nonneg fun x _ => mul_nonneg (μ.nn x) ((D x).nn i)

omit [DecidableEq Y] in
lemma balance (D : X → Lottery (Option Y)) :
    load μ D none = 1-∑ i, load μ D (some i) := by
  rw [eq_sub_iff_add_eq,← Fintype.sum_option,total]

omit [DecidableEq Y] in
def complete (r : Lottery Y) (a : Lottery (Option Y)) : Lottery Y where
  w i := a.w (some i) + a.w none*r.w i
  nn i := add_nonneg (a.nn _) (mul_nonneg (a.nn _) (r.nn _))
  mass := by rw [sum_add_distrib,← mul_sum,r.mass,mul_one,add_comm,← Fintype.sum_option,a.mass]

omit [DecidableEq Y] in
lemma finish (p : Lottery Y) (D : X → Lottery (Option Y))
    (hd : ∀ i, load μ D (some i) ≤ p.w i) :
    ∃ r : Lottery Y, Valid μ p (fun x => complete r (D x)) := by
  obtain ⟨r,hr⟩ := residual p _ hd
  refine ⟨r,fun i => ?_⟩
  have he := hr i
  rw [← balance] at he
  simpa only [load,complete,mul_add,← mul_assoc,sum_add_distrib,← sum_mul] using he

theorem realize (p : Lottery Y) (d : ℝ)
    (h : ∀ S, confined μ A S ≤ d + ∑ i ∈ S, p.w i) :
    ∃ D : X → Lottery Y, Valid μ p D ∧ 1-d ≤ hits μ A D := by
  obtain ⟨D,h0,hd⟩ := select μ A p.w p.nn d h
  obtain ⟨r,hr⟩ := finish μ p D.row hd
  refine ⟨_,hr,?_⟩
  rw [balance] at h0
  refine le_trans (by linarith only [h0] : 1-d ≤ ∑ i, load μ D.row (some i)) ?_
  unfold load hits
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nn x)
  rw [← sum_subset (subset_univ (A x)) (f := fun i => (D.row x).w (some i))
    (fun i _ hi => D.valid x _ (by simp [offer,hi]))]
  exact sum_le_sum fun i _ => le_add_of_nonneg_right
    (mul_nonneg ((D.row x).nn none) (r.nn i))

/-- The sharp cut formula, for every list law including laws with repeats. -/
theorem optimum (p : Lottery Y) :
    ∃ (D : X → Lottery Y) (S : Finset Y), Valid μ p D ∧
      hits μ A D + confined μ A S = 1 + ∑ i ∈ S, p.w i ∧
      ∀ E, Valid μ p E → hits μ A E ≤ hits μ A D := by
  obtain ⟨S,_,hs⟩ := exists_max_image univ
    (fun S => confined μ A S - ∑ i ∈ S, p.w i) univ_nonempty
  obtain ⟨D,hd,hv⟩ := realize μ A p _ (fun B =>
    sub_le_iff_le_add.mp (hs B (mem_univ _)))
  exact ⟨D,S,hd,by linarith [cut μ A p D hd S],fun E he => by linarith [cut μ A p E he S]⟩
