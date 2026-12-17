import FiniteLabels.Projection
import FiniteLabels.Continuous

noncomputable section
open Finset
namespace FiniteLabels.Successive.Source
variable {T : Type} [Fintype T] [DecidableEq T]
variable (Q : Source T) (H : Finset T)

/-- Only the rank condition for each light token is needed. This allows
all supported tokens to be heavy when there are fewer than h. -/
def Ranked (h : ℕ) := ∀ i ∉ H, 0 < Q.q.w i →
  h ≤ H.card ∧ ∀ j ∈ H, Q.q.w i ≤ Q.q.w j

def Bounded (δ : ℝ) := ∀ S : Finset T, S.card ≤ 2 →
  1-Q.consume H S ≤ S.card * δ

variable {Q H} {h : ℕ}

lemma ranked_row (hH : Q.Ranked H h) (S : Finset T) (hs : S.card ≤ 2)
    (i : T) (hi : i ∈ S \ H) :
    ((h:ℝ)+1-(S ∩ H).card)*Q.q.w i ≤ left Q.q (S ∩ H) := by
  rcases (Q.q.nn i).eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact (Q.rem H S hs).le
  have hh := (mem_sdiff.mp hi).2
  obtain ⟨hc,hr⟩ := hH i hh e
  let R := H \ (S ∩ H)
  have hl : insert i R ⊆ univ \ (S ∩ H) := by
    intro j hj
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hj with hj|hj
    · rw [hj];exact fun a => hh (mem_inter.mp a).2
    · exact (mem_sdiff.mp hj).2
  have h1 : i ∉ R := fun hr => hh (mem_sdiff.mp hr).1
  have hm : (R.card:ℝ) + (S ∩ H).card = H.card := by
    exact_mod_cast card_sdiff_add_card_eq_card inter_subset_right
  have ht := sum_le_sum_of_subset_of_nonneg (f := Q.q.w) hl (fun i _ _ => Q.q.nn i)
  rw [sum_insert h1] at ht
  have hsum := sum_le_sum (s := R) (fun j hj => hr j (mem_sdiff.mp hj).1)
  rw [sum_const,nsmul_eq_mul] at hsum
  unfold left
  have hc' : (h:ℝ) ≤ H.card := by exact_mod_cast hc
  linarith only [ht,hsum,mul_le_mul_of_nonneg_right (hc'.trans_eq hm.symm) e.le]

lemma ranked_bound (hH : Q.Ranked H h) : Q.Bounded H (1/((h:ℝ)+1)) := by
  intro S hs
  have pos := Q.rem H S hs
  have hp : 0 < (h:ℝ)+1 := by positivity
  rcases le_or_gt ((h:ℝ)+1) S.card with e|e
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
    nlinarith [Q.cpos H S hs]
  let a := ((S ∩ H).card:ℝ)
  let b := ((S \ H).card:ℝ)
  have eq : b+a = S.card := by
    have he : S \ H = S \ (S ∩ H) := by ext;simp
    unfold a b
    rw [he];exact_mod_cast card_sdiff_add_card_eq_card inter_subset_left
  have ha : 0 ≤ a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have h1 := sum_le_sum (s := S \ H) (fun i hi => ranked_row hH S hs i hi)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at h1
  let r := left Q.q (S ∩ H)
  let l := left Q.q S
  have he : ((h:ℝ)+1-a)*(r-l) ≤ b*r := by
    have ht : r-l = ∑ i ∈ S \ H, Q.q.w i := sub_eq_of_eq_add' (Q.budget S H).symm
    rw [ht];exact h1
  have h2 : b*((h:ℝ)+1) ≤ S.card*((h:ℝ)+1-a) := by
    rw [← eq] at e ⊢
    nlinarith
  have h3 : (1-l/r)*((h:ℝ)+1) ≤ S.card := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (h:ℝ)+1-a)
    rw [show 1-l/r=(r-l)/r by rw [sub_div,div_self pos.ne'],div_mul_eq_mul_div,
      ← mul_div_assoc,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right h2 pos.le]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp]
  exact h3

variable (Q H) {S : Finset T}

lemma consume_le (hs : S.card ≤ 2) : Q.consume H S ≤ 1 := by
  exact (le_add_of_nonneg_right
    (sum_nonneg fun i _ => Q.rnn H S hs i)).trans_eq (Q.normalized H S hs)

lemma support_step (hs : S.card ≤ 2) (a i : T) (hi : 0 < (Q.step H S hs a).w i) :
    i = a ∨ i ∈ S := by
  by_contra! h
  simp [step,repeatMass,Ne.symm h.1,h.2] at hi

lemma lower_step (hs : S.card ≤ 2) (a : T) (f : T → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Q.consume H S * f a ≤ (Q.step H S hs a).mean f := by
  rw [step_mean]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (Q.rnn H S hs i) (hf i))

lemma step_mono (hs : S.card ≤ 2) (a : T) (f : T → ℝ) {b : ℝ}
    (h : ∀ i, i = a ∨ i ∈ S → f i ≤ b) : (Q.step H S hs a).mean f ≤ b := by
  refine le_trans ?_ ((Q.step H S hs a).mean_const b).le
  refine sum_le_sum fun i _ => ?_
  rcases ((Q.step H S hs a).nn i).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (h i (Q.support_step H hs a i e)) e.le

lemma subset_project (u : Three T) (f : Three T → ℝ) {b : ℝ}
    (h : ∀ v, Transport.members v ⊆ Transport.members u → f v ≤ b) :
    (Q.project H u).mean f ≤ b := by
  simp only [project,Lottery.mix_mean,Lottery.send_mean]
  apply step_mono
  intro i hi
  apply step_mono
  intro j hj
  apply h
  have m (k : Fin 3) : u k ∈ Transport.members u :=
    (Transport.mem_members u _).mpr ⟨k,rfl⟩
  have mi : i ∈ Transport.members u := by
    rcases hi with rfl|hi
    · exact m 1
    · rw [mem_singleton.mp hi];exact m 0
  have mj : j ∈ Transport.members u := by
    rcases hj with rfl|hj
    · split;exact m 1;exact m 2
    · simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact m 0
      · exact mi
  intro t ht
  obtain ⟨k,rfl⟩ := (Transport.mem_members _ _).mp ht
  fin_cases k
  · exact m 0
  · exact mi
  · exact mj

variable {Q H} {δ : ℝ}

lemma compare_row (hb : Q.Bounded H δ) (hd : 0 ≤ δ)
    (x y z : T) (hy : y ≠ x) (f : Three T → ℝ) (hf : ∀ u, f u ∈ UnitI) :
    f ![x,y,z] - 3*δ ≤ (Q.project H ![x,y,z]).mean f := by
  have a := hb {x} (by simp)
  have b := hb {x,y} (small x y)
  rw [card_singleton,Nat.cast_one,one_mul] at a
  have b' := b.trans (mul_le_mul_of_nonneg_right
    (show ((#{x,y}:ℕ):ℝ) ≤ 2 by exact_mod_cast small x y) hd)
  have hl := Q.lower_step H (small x y) z (fun j => f ![x,y,j]) (fun j => (hf _).1)
  have hn := Q.rnn H {x} (by simp) x
  have hn' : 0 ≤ (Q.step H {x} (by simp) y).mean fun j => f ![x,x,j] :=
    sum_nonneg fun j _ => mul_nonneg ((Q.step H {x} (by simp) y).nn j) (hf _).1
  rw [project_mean,if_neg hy]
  have hc := Q.cpos H {x} (by simp)
  have hprod : 1-3*δ ≤ Q.consume H {x} * Q.consume H {x,y} := by
    nlinarith [Q.consume_le H (S := {x}) (by simp),Q.consume_le H (small x y)]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,mul_nonneg hn hn',
    mul_le_mul_of_nonneg_right hprod (hf ![x,y,z]).1,
    mul_le_mul_of_nonneg_left (hf ![x,y,z]).2 hd]

lemma compare (hb : Q.Bounded H δ) (hd : 0 ≤ δ)
    (f : Three T → ℝ) (hf : ∀ u, f u ∈ UnitI) :
    Q.original.mean f - 3*δ ≤ (Q.law H).mean f := by
  rw [← projection,← Q.original.mean_const (3*δ),← Lottery.mean_sub,orig_mean,orig_mean]
  apply Lottery.mean_mono
  intro x
  refine sum_le_sum fun y _ => ?_
  rcases ((Q.draw {x} (by simp)).nn y).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left
      (Lottery.mean_mono _ fun z => compare_row hb hd x y z
        (fun hh => Q.fresh _ _ y e (mem_singleton.mpr hh)) f hf) e.le
