import FiniteLabels.Game

/-! Theorem 1, finite-budget part. The quantifier formulation of the
minimax value avoids arbitrary defaults for suprema of empty sets. -/
noncomputable section
open Finset MeasureTheory
namespace FiniteLabels

variable {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]
  {m : ℕ} [NeZero m] {r : ℝ}

def Upper (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (r : ℝ) (shared : Bool) :=
  ∀ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
    (q p : Lottery T) (F : Full T I), F.out q.w = p.w →
    ∃ (Ω : Type) (_ : Fintype Ω) (U : Protocol Ω T I m q.w),
      (shared = true ∨ Fintype.card Ω = 1) ∧ U.out = p.w ∧
      F.hit q.w - U.accept ≤ r ∧ F.hit q.w - U.hit ≤ r

def Lower (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (r : ℝ) (shared : Bool) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (q : Lottery (Fin n)) (F : Full (Fin n) I),
    ∀ (Ω : Type) (_ : Fintype Ω) (U : Protocol Ω (Fin n) I m q.w),
      (shared = true ∨ Fintype.card Ω = 1) → U.out = F.out q.w →
      r-ε ≤ F.hit q.w - U.accept ∧ r-ε ≤ F.hit q.w - U.hit

def Minimax (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (r : ℝ) (shared : Bool) :=
  Upper I m r shared ∧ Lower I m r shared

omit [NeZero m] in
theorem minimax_unique {s t : ℝ} {shared} (hs : Minimax I m s shared)
    (ht : Minimax I m t shared) : s = t := by
  have aux (a b : ℝ) (upper : Upper I m a shared) (lower : Lower I m b shared) : b ≤ a := by
    by_contra! hx
    obtain ⟨n,q,F,hl⟩ := lower ((b-a)/2) (by linarith)
    let p : Lottery (Fin n) := ⟨F.out q.w,fun i =>
      sum_nonneg fun xs _ => mul_nonneg (prod_nonneg fun _ _ => q.nn _) (F.nn xs i),F.total _ q.mass⟩
    obtain ⟨J,inst,U,hc,hv,hp,_⟩ := upper _ _ _ q p F rfl
    linarith [(hl J inst U hc hv).1]
  exact le_antisymm (aux t s ht.1 hs.2) (aux s t hs.1 ht.2)

variable [Nonempty I]

theorem public_upper (h : Game (risk (m := m) (Fintype.card I)) r) :
    Upper I m r true := by
  intro T fi de q p F valid
  obtain ⟨ν,hν⟩ := h.1
  let μ := (ν : Measure (Space m))
  have hInt (x : ℝ) (hx : x ∈ UnitI) : Integrable
      (fun w : Space m => (asGrid w).profile (Fintype.card I) x) μ :=
    (profile_coord Fintype.card_pos.ne' hx).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨J,inst,U,hv,ha⟩ := achieve_measure (I := I) μ asGrid q p
    (fun S => hInt _ (subset_range q S))
  have hu : 1 - U.accept ≤ 1 - F.hit q.w + r := by
    apply (ha _).mpr
    intro S
    have hb := hν _ (subset_range q S)
    have hc := F.cut _ q.nn q.mass S
    rw [valid] at hc
    unfold risk loss at hb
    rw [integral_sub (hInt _ (subset_range q S)) (integrable_const _)] at hb
    simp only [integral_const,probReal_univ,one_smul] at hb
    linarith
  exact ⟨J,inst,U,Or.inl rfl,hv,by linarith,by linarith [U.accept_le_hit]⟩

theorem fixed_upper (h : Game (loss (m := m) (Fintype.card I)) r) :
    Upper I m r false := by
  intro T fi de q p F valid
  obtain ⟨w,hw⟩ := h.1
  let L : Lottery Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  let P := fun _ : Unit => asGrid w
  have hh (x) (hx : x ∈ UnitI) : avg L P (Fintype.card I) x - x^Fintype.card I ≤ r := by
    simpa [avg,P,L] using (show (asGrid w).profile _ x - _ ≤ r from hw _ hx)
  obtain ⟨U,_,hv,ha,hh'⟩ := upper_transfer L P q p hh F valid
  exact ⟨Unit,inferInstance,U,Or.inr (by simp),hv,ha,hh'⟩

/-- The target and alphabet size are independent of the public support.
The input depends only on the accuracy, k and m. -/
lemma hard_lower {shared : Bool}
    (test : ∀ (A : Type) (_ : Fintype A) (L : Lottery A) (P : A → Grid m),
      (shared = true ∨ Fintype.card A = 1) → ∀ u < r, ∃ x ∈ UnitI,
      u < ∑ o, L.w o * ((P o).profile (Fintype.card I) x - x^Fintype.card I)) :
    Lower I m r shared := by
  intro ε he
  let C := (Fintype.card I : ℝ) + Fintype.card I * (m:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((C+1)/(ε/2)) 1)
  have h1 : 1 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hn' : 2 ≤ n := by exact_mod_cast h1
  let : NeZero n := ⟨by omega⟩
  have hn0 : (0:ℝ) < n := by positivity
  have hc : (C+1) * (1/(n:ℝ)) < ε/2 := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hn0,mul_comm (ε/2)]
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < ε/2)).mp ((le_max_left _ _).trans_lt hn)
  have hp : (1/(n:ℝ))^Fintype.card I ≤ 1/(n:ℝ) :=
    pow_le_of_le_one (by positivity) ((div_le_one hn0).mpr h1.le) Fintype.card_pos.ne'
  let q : Lottery (Fin n) := ⟨Hard.uniform n,Hard.uniform_nn,Hard.uniform_mass⟩
  refine ⟨n,q,Hard.best n I,?_⟩
  intro A fa U hA valid
  obtain ⟨x,hx,hcost⟩ := test A fa U.coin U.grids hA (r-ε/2) (by linarith)
  have w := hcost.trans_le (Hard.lower hn' U valid hx.1 hx.2)
  unfold C at hc
  have h : r-ε ≤ (Hard.best n I).hit q.w - U.hit := by
    change r-ε ≤ (Hard.best n I).hit (Hard.uniform n) - U.hit
    linarith
  exact ⟨h.trans (sub_le_sub_left U.accept_le_hit _), h⟩

theorem public_minimax (h : Game (risk (m := m) (Fintype.card I)) r) :
    Minimax I m r true := by
  refine ⟨public_upper h,hard_lower ?_⟩
  intro A fa L P _ u hu
  obtain ⟨x,hx,hh⟩ := h.2 (atomic L (fun o => asPoint (P o))) u hu
  rw [atomic_risk] at hh
  exact ⟨x,hx,hh⟩

theorem fixed_minimax (h : Game (loss (m := m) (Fintype.card I)) r) :
    Minimax I m r false := by
  refine ⟨fixed_upper h,hard_lower ?_⟩
  intro A fa L P ha u hu
  have hcard : Fintype.card A = 1 := ha.resolve_left (by decide)
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hcard
  obtain ⟨x,hx,hh⟩ := h.2 (asPoint (P i)) u hu
  refine ⟨x,hx,?_⟩
  have eq : (∑ o, L.w o * ((P o).profile (Fintype.card I) x - x^Fintype.card I)) =
      ∑ o, L.w o * ((P i).profile (Fintype.card I) x - x^Fintype.card I) :=
    sum_congr rfl fun a _ => by rw [hi a]
  rw [eq,← sum_mul,L.mass,one_mul]
  exact hh

theorem theorem_one (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (m : ℕ) [NeZero m] :
    (∃ r, Game (loss (m := m) (Fintype.card I)) r ∧ Minimax I m r false) ∧
    (∃ r, Game (risk (m := m) (Fintype.card I)) r ∧ Minimax I m r true) := by
  obtain ⟨r,h⟩ := fixed_exists (m := m) (k := Fintype.card I) Fintype.card_pos.ne'
  obtain ⟨s,g⟩ := public_exists (m := m) (k := Fintype.card I) Fintype.card_pos.ne'
  exact ⟨⟨r,h,fixed_minimax h⟩,⟨s,g,public_minimax g⟩⟩
