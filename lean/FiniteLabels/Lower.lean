import FiniteLabels.Benchmark
noncomputable section
open Finset
namespace FiniteLabels
variable {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]
variable {m n : ℕ} [NeZero m] [NeZero n]

lemma power_error {x y : ℝ} (hx : 0 ≤ x) (hl : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    y^k - x^k ≤ k * (y-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := pow_le_one₀ (hx.trans hl) hy (n := k)
    have h2 := pow_le_pow_left₀ hx hl k
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hl.trans hy)),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hl)]

namespace Hard
variable [Nonempty I]

lemma round_up {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ S : Finset (Fin n), (∀ a b, a ≤ b → b ∈ S → a ∈ S) ∧
      x ≤ ∑ a ∈ S, uniform n a ∧
      (∑ a ∈ S, uniform n a) ≤ 1 ∧
      (∑ a ∈ S, uniform n a) ≤ x + 1 / (n:ℝ) := by
  let a := ⌈x*(n:ℝ)⌉₊
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha : a ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn.le hx1)
  let S := univ.filter fun i : Fin n => i.val < a
  have eq : S.card = a := by
    have he : S.image Fin.val = range a := by
      ext k
      simp only [S,mem_image,mem_filter,mem_univ,true_and,mem_range]
      constructor
      · rintro ⟨i,hi,rfl⟩; exact hi
      · exact fun h => ⟨⟨k,lt_of_lt_of_le h ha⟩,h,rfl⟩
    simpa [card_image_of_injective S Fin.val_injective] using congrArg Finset.card he
  have hu : (∑ i ∈ S, uniform n i) = a / (n:ℝ) := by
    simp [uniform,eq,div_eq_mul_inv]
  refine ⟨S,fun i j h hj => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h (mem_filter.mp hj).2⟩,?_⟩
  rw [hu]
  refine ⟨(le_div_iff₀ hn).mpr (Nat.le_ceil _),(div_le_one hn).mpr (by exact_mod_cast ha),?_⟩
  apply (div_le_iff₀ hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hx hn.le)).le

/-- A hard target is defined by an actual full-information action, independent
of the protocol under test. The hit comparison includes arbitrary guesses. -/
theorem lower (hn : 2 ≤ n) (P : Protocol Ω (Fin n) I m (uniform n))
    (valid : P.out = target n I) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (∑ o, P.coin.w o * ((P.grids o).profile (Fintype.card I) x - x^Fintype.card I)) ≤
      (best n I).hit (uniform n) - P.hit +
        (Fintype.card I + Fintype.card I * (m:ℝ)) * (1/(n:ℝ)) +
        (1/(n:ℝ)) ^ Fintype.card I := by
  have hu : 0 < uniform n 0 := by unfold uniform; positivity
  obtain ⟨S,hs,hl,hhi,hgap⟩ := round_up (n := n) h0 h1
  have h := P.necessary_avg hu (by rw [valid, zero_target hn]) S h0 h1 hl
  rw [valid] at h
  have h2 := initial (I := I) S hs
  have he := power_error h0 hl hhi (Fintype.card I)
  have hg := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have hc := P.hit_cap (δ := 1/(n:ℝ)) hu.le (fun i => le_rfl)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.coin.mass,one_mul]
  rw [hit_exact hn]
  linarith [P.total]

end Hard

/-- Any uniform lower bound for the partition game gives a lower bound
for actual hit loss on a single sequence of finite, target-valid tasks. -/
def GridLower (Ω : Type) [Fintype Ω] (k m : ℕ) [NeZero m] (r : ℝ) : Prop :=
  ∀ (coin : Lottery Ω) (grids : Ω → Grid m), ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
    r ≤ ∑ o, coin.w o * ((grids o).profile k x - x^k)

def HitLower (Ω I : Type) [Fintype Ω] [Fintype I] [DecidableEq I] (m : ℕ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (_ : NeZero n) (q : Fin n → ℝ) (F : Full (Fin n) I),
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
    ∀ P : Protocol Ω (Fin n) I m q, P.out = F.out q → r - ε ≤ F.hit q - P.hit

theorem lower_transfer [Nonempty I] {r : ℝ}
    (h : GridLower Ω (Fintype.card I) m r) : HitLower Ω I m r := by
  intro ε he
  let C := (Fintype.card I : ℝ) + Fintype.card I * (m:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((C+1)/ε) 1)
  have h1 : 1 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  have hn' : 2 ≤ n := by exact_mod_cast (show 1 < (n:ℝ) from h1)
  let : NeZero n := ⟨by omega⟩
  have hn0 : (0:ℝ) < n := by positivity
  have hc : (C+1) * (1/(n:ℝ)) < ε := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ hn0,mul_comm ε]
    exact (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hn)
  have hp : (1/(n:ℝ))^Fintype.card I ≤ 1/(n:ℝ) :=
    pow_le_of_le_one (by positivity) ((div_le_one hn0).mpr h1.le) Fintype.card_pos.ne'
  refine ⟨n,inferInstance,Hard.uniform n, Hard.best n I, Hard.uniform_nn,Hard.uniform_mass,?_⟩
  intro P hP
  obtain ⟨x,h0,hx,hcost⟩ := h P.coin P.grids
  have w := hcost.trans (Hard.lower hn' P hP h0 hx)
  unfold C at hc
  linarith
