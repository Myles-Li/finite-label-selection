import FiniteLabels.Variation

noncomputable section
open Set Filter Topology
namespace FiniteLabels.Peak

variable {m n : ℕ} {a b c d w x y : ℝ} {f g : ℝ → ℝ}

lemma err_left (n : ℕ) (a b : ℝ) : err n a b a = 0 := by simp [err]
lemma err_right (n : ℕ) (hab : a < b) : err n a b b = 0 := by
  rw [err,sec,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']; ring

lemma err_scale (n : ℕ) (hd : 0 < d) (hab : a < b) (x : ℝ) :
    err n (d*a) (d*b) (d*x) = d^(n+1)*err n a b x := by
  have h := sub_pos.mpr hab
  have h' := sub_pos.mpr (mul_lt_mul_of_pos_left hab hd)
  unfold err sec
  rw [mul_pow,mul_pow,mul_pow]
  field_simp

lemma sec_flip (n : ℕ) (a b : ℝ) : sec n a b = sec n b a := by
  unfold sec
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

lemma err_alt (n : ℕ) (hab : a < b) (x : ℝ) :
    err n a b x = b^(n+1)-(b-x)*sec n a b-x^(n+1) := by
  have h := err_right n hab
  unfold err at *
  linarith

lemma err_drop (hn : 1 ≤ n) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b)
    (hx : x < b) : err n c b x < err n a b x := by
  have hc := ha.trans hac.le
  have hb := hc.trans hcb.le
  have hh : sec n b a < sec n b c :=
    (strict hn).secant_strict_mono hb ha hc (hac.trans hcb).ne hcb.ne hac
  rw [sec_flip n b a,sec_flip n b c] at hh
  rw [err_alt n hcb,err_alt n (hac.trans hcb)]
  linarith [mul_lt_mul_of_pos_left hh (sub_pos.mpr hx)]

lemma err_extend (hn : 1 ≤ n) (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (hx : a ≤ x) : err n a b x ≤ err n a c x := by
  rcases hbc.eq_or_lt with rfl|hbc
  · exact le_rfl
  have hh : sec n a b < sec n a c :=
    (strict hn).secant_strict_mono ha (ha.trans hab.le) (ha.trans (hab.trans hbc).le)
      hab.ne' (hab.trans hbc).ne' hbc
  unfold err
  linarith [mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr hx)]

/-- A continuous error curve with m+1 cells on the unnormalized domain. -/
structure Route (n m : ℕ) (c : ℝ) (f : ℝ → ℝ) where
  node : ℕ → ℝ
  first : 0 < node 0
  last : node m = c
  step : ∀ j < m, node j < node (j+1)
  flat : ∀ x ∈ Icc 0 (node 0), f x = node 0 ^ (n+1) - x^(n+1)
  chord : ∀ j < m, ∀ x ∈ Icc (node j) (node (j+1)), f x = err n (node j) (node (j+1)) x
  cont : Continuous f

def joinLine (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ a then f x else err n a b x

namespace Route
variable (F : Route n m c f)
lemma pos (j) (hj : j ≤ m) : 0 < F.node j := by
  induction j with
  | zero => exact F.first
  | succ j ih => exact (ih (by omega)).trans (F.step j hj)
lemma stop_pos (F : Route n m c f) : 0 < c := (F.pos _ le_rfl).trans_eq F.last
lemma end_zero (F : Route n m c f) : f c = 0 := by
  rw [← F.last]
  cases m with
  | zero => rw [F.flat _ ⟨F.first.le,le_rfl⟩,sub_self]
  | succ m =>
    have hs := F.step m (by omega)
    rw [F.chord m (by omega) _ ⟨hs.le,le_rfl⟩,err_right n hs]

def base (n : ℕ) (ha : 0 < a) : Route n 0 a (fun x => a^(n+1)-x^(n+1)) :=
  ⟨fun _ => a,ha,rfl,fun j h => (Nat.not_lt_zero j h).elim,fun _ _ => rfl,
    fun j h => (Nat.not_lt_zero j h).elim,by fun_prop⟩

lemma end_le (j) (hj : j ≤ m) : F.node j ≤ c := by
  have hh (i) (hi : i ≤ m) (hji : j ≤ i) : F.node j ≤ F.node i := by
    induction i with
    | zero => rw [show j=0 by omega]
    | succ i ih =>
      rcases hji.eq_or_lt with he|he
      · rw [he]
      · exact (ih (by omega) (by omega)).trans (F.step i hi).le
  exact (hh m le_rfl hj).trans_eq F.last

def append (F : Route n m c f) (hd : c < d) :
    Route n (m+1) d (joinLine n c d f) where
  node j := if j ≤ m then F.node j else d
  first := by simpa using F.first
  last := by simp
  step j hj := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · simpa only [if_pos h.le,if_pos (Nat.succ_le_of_lt h)] using F.step j h
    · subst j;simp [F.last,hd]
  flat x hx := by
    simp only [Nat.zero_le,if_true] at hx ⊢
    rw [joinLine,if_pos (hx.2.trans (F.end_le 0 (by omega))),F.flat x hx]
  chord j hj x hx := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · simp only [if_pos h.le,if_pos (Nat.succ_le_of_lt h)] at hx ⊢
      rw [joinLine,if_pos (hx.2.trans (F.end_le _ h)),F.chord j h x hx]
    · subst j
      simp [F.last] at hx ⊢
      unfold joinLine
      split
      · next he =>
        rw [le_antisymm he hx.1,F.end_zero,err_left]
      · rfl
  cont := F.cont.if_le (by unfold err;fun_prop) continuous_id continuous_const
    (fun x hx => by change x = c at hx;rw [hx,F.end_zero,err_left])

def scale (F : Route n m c f) (hd : 0 < d) :
    Route n m (d*c) (fun x => d^(n+1)*f (x/d)) where
  node j := d * F.node j
  first := mul_pos hd F.first
  last := by rw [F.last]
  step j hj := mul_lt_mul_of_pos_left (F.step _ hj) hd
  flat x hx := by
    rw [F.flat _ ⟨div_nonneg hx.1 hd.le,(div_le_iff₀' hd).mpr hx.2⟩,mul_pow,div_pow]
    field_simp
  chord j hj x hx := by
    rw [F.chord _ hj _ ⟨(le_div_iff₀' hd).mpr hx.1,(div_le_iff₀' hd).mpr hx.2⟩,
      ← err_scale n hd (F.step j hj),mul_div_cancel₀ _ hd.ne']
  cont := continuous_const.mul (F.cont.comp (continuous_id.div_const _))
