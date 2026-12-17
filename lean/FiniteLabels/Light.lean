import FiniteLabels.Polynomial

noncomputable section
open Finset
open scoped Classical
namespace FiniteLabels.Successive
open Transport
variable {T : Type} [Fintype T] [DecidableEq T]

def heavy (H : Finset T) (q : Lottery T) (i : T) := if i ∈ H then q.w i else 0
def light (H : Finset T) (q : Lottery T) (i : T) := if i ∈ H then 0 else q.w i

variable (H : Finset T) (q : Lottery T)
lemma heavy_nn (i) : 0 ≤ heavy H q i := by unfold heavy;split;exact q.nn _;exact le_rfl
lemma light_nn (i) : 0 ≤ light H q i := by unfold light;split;exact le_rfl;exact q.nn _
lemma add_mass (i) : heavy H q i + light H q i = q.w i := by
  by_cases h : i ∈ H <;> simp [light,heavy,h]

lemma sum_light : ∑ i, light H q i = left q H := by
  rw [left_eq,eq_sub_iff_add_eq]
  have e : ∑ i, heavy H q i = ∑ i ∈ H, q.w i := by simp [heavy]
  rw [← e,add_comm,← sum_add_distrib]
  simp only [add_mass,q.mass]

lemma left_nn : 0 ≤ left q H := by
  rw [← sum_light]; exact sum_nonneg fun i _ => light_nn H q i

def normlight (i : T) := light H q i / left q H
lemma norm_nn (i) : 0 ≤ normlight H q i :=
  div_nonneg (light_nn _ _ _) (left_nn _ _)

lemma norm_sum : ∑ i, normlight H q i ≤ 1 := by
  unfold normlight
  rw [← sum_div,sum_light]
  by_cases h : left q H = 0
  · simp [h]
  · exact (div_self h).le

lemma norm_cancel (i) : left q H * normlight H q i = light H q i := by
  unfold normlight
  rcases (left_nn H q).eq_or_lt with h|h
  · have hl : light H q i ≤ left q H :=
      (single_le_sum (f := light H q) (fun _ _ => light_nn H q _) (mem_univ i)).trans_eq
        (sum_light H q)
    rw [← h,zero_mul];linarith [light_nn H q i]
  · exact mul_div_cancel₀ _ h.ne'

def mass (B : Finset T) : Option T → ℝ
  | none => left q H
  | some i => if i ∈ B then heavy H q i else 0

def combine (H B S : Finset T) := (B ∩ H) ∪ (S \ H)

lemma combined (B S : Finset T) :
    (∑ i ∈ combine H B S, q.w i) = ∑ i ∈ B, heavy H q i + ∑ i ∈ S, light H q i := by
  rw [combine,sum_union (by simp [Finset.disjoint_left];tauto)]
  have e : B ∩ H = B.filter (· ∈ H) := by ext;simp
  have e' : S \ H = S.filter (· ∉ H) := by ext;simp
  simp only [e,e',sum_filter,heavy,light,ite_not]

lemma push (B S : Finset T) (y : Option T) :
    ∑ i ∈ combine H B S, (if mask H i = y then q.w i else 0) =
      mass H q B y * (if y = none then ∑ i ∈ S, normlight H q i else 1) := by
  cases y with
  | none =>
    simp only [mass,if_true,mul_sum,norm_cancel]
    rw [combine,sum_union (by simp [Finset.disjoint_left];tauto)]
    rw [sum_eq_zero (s := B ∩ H) (by
      intro i hi
      simp [mask,(mem_inter.mp hi).2]),zero_add]
    have he : S \ H = S.filter (· ∉ H) := by ext;simp
    rw [he,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ H <;> simp [mask,light,h]
  | some j =>
    have eq (i) : (if mask H i = some j then q.w i else 0) =
        if i = j then heavy H q i else 0 := by
      by_cases h : i ∈ H <;> simp [mask,heavy,h]
    simp only [eq,sum_ite_eq',mass,reduceCtorEq,if_false,mul_one]
    by_cases h : j ∈ H <;> simp [combine,h,heavy]
    
namespace Source
variable (Q : Source T)
def cutPoly (B : Finset T) := poly Q.tilt (mass H Q.q B)

lemma formula (B S : Finset T) :
    confined (Q.law H) members (combine H B S) =
      Q.cutPoly H B (∑ i ∈ S, normlight H Q.q i) :=
  confined_eq _ _ _ _ (Q.tilted H) _ _ _ (push H Q.q B S)

lemma coeff_nn (B a) : 0 ≤ weighted Q.tilt (mass H Q.q B) a := by
  apply mul_nonneg (Q.tilt_nn _)
  refine prod_nonneg fun i _ => ?_
  cases a i with
  | none => exact left_nn _ _
  | some j => exact ite_nonneg (heavy_nn _ _ _) le_rfl

lemma coeff_total : ∑ a, weighted Q.tilt (mass H Q.q univ) a = 1 := by
  have e (y) : (∑ i, if mask H i = y then Q.q.w i else 0) = mass H Q.q univ y := by
    cases y with
    | none =>
      rw [mass,← sum_light]
      exact sum_congr rfl fun i _ => by by_cases h : i ∈ H <;> simp [mask,light,h]
    | some j =>
      have eq (i) : (if mask H i = some j then Q.q.w i else 0) =
          if i = j then heavy H Q.q i else 0 := by
        by_cases h : i ∈ H <;> simp [mask,heavy,h]
      simp [eq,mass]
  have hh := collapse Q.tilt (mask H) Q.q.w
  simp_rw [e,← Q.tilted H] at hh
  exact hh.symm.trans (Q.law H).mass

lemma coeff_bound (B) : ∑ a, weighted Q.tilt (mass H Q.q B) a ≤ 1 := by
  have h (B : Finset T) (y : Option T) : 0 ≤ mass H Q.q B y := by
    cases y with
    | none => exact left_nn _ _
    | some j => exact ite_nonneg (heavy_nn _ _ _) le_rfl
  refine le_trans ?_ (coeff_total H Q).le
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (prod_le_prod
    (fun i _ => h B (a i)) ?_) (Q.tilt_nn _)
  intro i _
  cases a i with
  | none => exact le_rfl
  | some j =>
    by_cases h : j ∈ B <;> simp [mass,h,heavy_nn]

variable (p : Lottery T)

def net (z : ℝ) (B : Finset T) := Q.cutPoly H B z - ∑ i ∈ B, heavy H p i
def peak (z : ℝ) := univ.sup' univ_nonempty (Q.net H p z)

lemma below (z B) : Q.net H p z B ≤ Q.peak H p z := le_sup' _ (mem_univ _)
lemma at_peak (z) : ∃ B, Q.peak H p z = Q.net H p z B := by
  obtain ⟨B,_,he⟩ := exists_mem_eq_sup' univ_nonempty (Q.net H p z)
  exact ⟨B,he⟩

def curve : Curve where
  K := Q.peak H p
  cont := by
    unfold peak
    refine Continuous.finset_sup'_apply (f := fun B z => Q.net H p z B) univ_nonempty ?_
    intro B _
    unfold net cutPoly poly
    fun_prop
  plane x hx := by
    obtain ⟨B,he⟩ := Q.at_peak H p x
    obtain ⟨t,ht,h⟩ := poly_plane _ _ (Q.coeff_nn H B) (Q.coeff_bound H B) x hx
    refine ⟨t,ht,fun y hy => le_trans ?_ (Q.below H p y B)⟩
    rw [he]
    unfold net cutPoly
    linarith only [h y hy]

theorem light_tests {d : ℝ} (hh : ∀ S, confined (Q.law H) members S ≤ d+∑ i ∈ S, p.w i)
    (S : Finset T) :
    (Q.curve H p).K (∑ i ∈ S, normlight H Q.q i) - ∑ i ∈ S, light H p i ≤ d := by
  obtain ⟨B,he⟩ := Q.at_peak H p (∑ i ∈ S, normlight H Q.q i)
  have he' := hh (combine H B S)
  rw [Q.formula,combined] at he'
  simp only [curve,he,net]
  linarith
