import FiniteLabels.Selecting

noncomputable section
open Finset
namespace FiniteLabels.Successive
open Transport

variable {T : Type} [Fintype T] [DecidableEq T] {m : ℕ}
    (H : Finset T) (q p : Lottery T)

def kind : Msg T m → Option T := Sum.elim some (fun _ => none)

lemma encode_heavy (L : T → Lottery (Fin m)) (i j : T) :
    (encode H L i).w (.inl j) = if i=j then (if i ∈ H then 1 else 0) else 0 := by
  by_cases h : i ∈ H <;> simp [encode,h,Lottery.pure,Lottery.send,Lottery.mix,Lottery.mean]

lemma encode_light (L : T → Lottery (Fin m)) (i : T) (g) :
    (encode H L i).w (.inr g) = if i ∈ H then 0 else (L i).w g := by
  by_cases h : i ∈ H
  · simp [encode,h,Lottery.pure]
  · have he (j : Fin m) : (Lottery.pure (Sum.inr j : Msg T m)).w (.inr g) =
        if j = g then 1 else 0 := by
      by_cases e : j = g <;> simp [Lottery.pure,e]
    rw [encode,if_neg h,if_neg h]
    change (∑ j, (L i).w j * (Lottery.pure (Sum.inr j : Msg T m)).w (.inr g)) = _
    simp only [he,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

lemma valid_encode (L : T → Lottery (Fin m)) : compatible H kind (encode H L) := by
  rintro i (j|g) h
  · rw [encode_heavy] at h
    by_cases e : i = j
    · subst j
      by_cases h' : i ∈ H <;> simp_all [kind,mask]
    · simp [e] at h
  · rw [encode_light] at h
    by_cases h' : i ∈ H <;> simp_all [kind,mask]

lemma table_heavy (L : T → Lottery (Fin m)) (i j : T) :
    (table q (encode H L)).w i (.inl j) = if i=j then heavy H q i else 0 := by
  simp [table,encode_heavy,mul_ite,heavy]

lemma col_heavy (L : T → Lottery (Fin m)) (j : T) :
    (table q (encode H L)).Q (.inl j) = heavy H q j := by
  simp [Joint.Q,table_heavy]

variable {H q} {f : T → Fin m → ℝ} {L : T → Lottery (Fin m)}

def Encodes (H : Finset T) (q : Lottery T) (L : T → Lottery (Fin m)) (f : T → Fin m → ℝ) :=
  ∀ i j, (table q (encode H L)).w i (.inr j) = left q H * f i j

theorem normalize [NeZero m] (hf : ∀ i j, 0 ≤ f i j)
    (ht : ∀ i, ∑ j, f i j = normlight H q i) : ∃ L, Encodes H q L f := by
  have rows (i) : ∃ a : Lottery (Fin m), ∀ j, normlight H q i * a.w j = f i j := by
    rcases (norm_nn H q i).eq_or_lt with h|h
    · refine ⟨Lottery.pure 0,fun j => ?_⟩
      have he := (single_le_sum (f := f i) (fun g _ => hf i g) (mem_univ j)).trans_eq (ht i)
      rw [← h,zero_mul];linarith [hf i j]
    · refine ⟨⟨fun j => f i j / normlight H q i,fun j => div_nonneg (hf i j) h.le,
        by rw [← sum_div,ht,div_self h.ne']⟩,fun j => mul_div_cancel₀ _ h.ne'⟩
  choose L he using rows
  refine ⟨L,fun i j => ?_⟩
  rw [← he,← mul_assoc,norm_cancel]
  simp [table,encode_light,light,ite_mul,mul_ite]

lemma Encodes.col (h : Encodes H q L f) (j) :
    (table q (encode H L)).Q (.inr j) = left q H*∑ i, f i j := by
  unfold Joint.Q
  simp only [h _,mul_sum]
