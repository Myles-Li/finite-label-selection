import FiniteLabels.Transport
import FiniteLabels.Benchmark

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
namespace Lottery

def mean (μ : Lottery X) (f : X → ℝ) := ∑ x, μ.w x * f x

variable (μ : Lottery X)
lemma mean_const (r : ℝ) : μ.mean (fun _ => r) = r := by
  rw [mean,← sum_mul,μ.mass,one_mul]

lemma mean_add (f g : X → ℝ) :
    μ.mean (fun x => f x+g x) = μ.mean f + μ.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_sub (f g : X → ℝ) :
    μ.mean (fun x => f x-g x) = μ.mean f - μ.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma scale (r : ℝ) (f : X → ℝ) :
    μ.mean (fun x => r*f x) = r*μ.mean f := by
  simp only [mean,mul_sum,mul_left_comm r]

lemma mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)

lemma mean_le {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : μ.mean f ≤ c :=
  (μ.mean_mono h).trans_eq (μ.mean_const c)

omit [Fintype Y] in
lemma mean_sum (f : X → Y → ℝ) (S : Finset Y) :
    μ.mean (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, μ.mean (fun x => f x i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

lemma mean_eq {f g : X → ℝ} (h : ∀ x, 0 < μ.w x → f x = g x) : μ.mean f = μ.mean g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with e|e
  · simp [← e]
  · rw [h x e]

lemma prob_le (x) : μ.w x ≤ 1 :=
  (single_le_sum (f := μ.w) (fun _ _ => μ.nn _) (mem_univ x)).trans_eq μ.mass

def mix (D : X → Lottery Y) : Lottery Y where
  w i := μ.mean (fun x => (D x).w i)
  nn _ := Transport.load_nn μ D _
  mass := Transport.total μ D

lemma mix_mean (D : X → Lottery Y) (f : Y → ℝ) :
    (μ.mix D).mean f = μ.mean (fun x => (D x).mean f) := by
  simp only [mean,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def pure (x : X) : Lottery X where
  w y := if x = y then 1 else 0
  nn _ := by split <;> simp
  mass := by simp

lemma pure_mean (x : X) (f : X → ℝ) : (pure x).mean f = f x := by simp [mean,pure,ite_mul]

def send (f : X → Y) := μ.mix fun x => pure (f x)

lemma send_mean (f : X → Y) (g : Y → ℝ) : (μ.send f).mean g = μ.mean (fun x => g (f x)) := by
  simp only [send,mix_mean,pure_mean]

def prodRows [DecidableEq I] (R : I → Lottery Y) : Lottery (I → Y) where
  w z := ∏ j, (R j).w (z j)
  nn z := prod_nonneg fun _ _ => (R _).nn _
  mass := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Y) (fun j i => (R j).w i)]
    simp [Lottery.mass]

def iid (I : Type) [Fintype I] [DecidableEq I] := prodRows fun _ : I => μ

end Lottery

namespace Transport

def members (xs : I → X) := univ.image xs

omit [Fintype X] in
lemma mem_members (xs : I → X) (i : X) : i ∈ members xs ↔ ∃ j, xs j = i := by
  simp [members]

lemma iid_cut [DecidableEq I] [DecidableEq X] (q : Lottery X) (S : Finset X) :
    confined (q.iid I) members S = (∑ i ∈ S, q.w i)^Fintype.card I := by
  rw [← all_prob (I := I)]
  unfold confined
  refine sum_congr rfl fun xs _ => ?_
  have h : members xs ⊆ S ↔ ∀ j, xs j ∈ S := by simp [members,subset_iff]
  split <;> split <;> first | rfl | tauto

end Transport
