import FiniteLabels.Realization

noncomputable section
open Finset
namespace FiniteLabels
variable {m k : ℕ} [NeZero m] (P : Grid m)

def residualCurve (k : ℕ) (d x : ℝ) := max (x^k-d) 0
def dif (k : ℕ) (d : ℝ) (j : Fin m) :=
  residualCurve k d (P.hi j) - residualCurve k d (P.lo j)

omit [NeZero m] in
lemma dif_bound (k : ℕ) (d : ℝ) (j : Fin m) :
    0 ≤ dif P k d j ∧ dif P k d j ≤ increment k P j := by
  have h := pow_le_pow_left₀ (P.bounds j).1 (P.bounds j).2.1 k
  unfold dif residualCurve increment
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub h le_rfl) le_rfl)
  · rcases le_total (P.hi j ^ k) d with h1|h1
    · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr (h.trans h1))]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h1)]
      linarith [le_max_left (P.lo j^k-d) 0]

def thin (k : ℕ) (d : ℝ) : Thinning m where
  keep j := dif P k d j / increment k P j
  nn j := div_nonneg (dif_bound P k d j).1 ((dif_bound P k d j).1.trans (dif_bound P k d j).2)
  le j := by
    have h := dif_bound P k d j
    rcases (h.1.trans h.2).eq_or_lt with h0|h0
    · simp [← h0]
    · exact (div_le_one h0).mpr h.2

def envelope (k : ℕ) (d x : ℝ) := P.integral (slopes k P (thin P k d)) x

omit [NeZero m] in
lemma thin_mass (k : ℕ) (d : ℝ) (j) :
    P.len j * slopes k P (thin P k d) j = dif P k d j := by
  rw [length_slope]
  change dif P k d j / increment k P j * _ = _
  by_cases hz : increment k P j = 0
  · have h := dif_bound P k d j
    rw [hz] at h
    rw [hz,mul_zero]
    exact le_antisymm h.1 h.2
  · exact div_mul_cancel₀ _ hz

omit [NeZero m] in
lemma earn_hi (hk : k ≠ 0) {d : ℝ} (hd : 0 ≤ d) (j) :
    ∑ i ∈ Iic j, P.len i * slopes k P (thin P k d) i =
      residualCurve k d (P.hi j) := by
  simp_rw [thin_mass,dif]
  rw [P.telescopes]
  simp [residualCurve,zero_pow hk,hd]

omit [NeZero m] in
lemma earn_lo (hk : k ≠ 0) {d : ℝ} (hd : 0 ≤ d) (j) :
    ∑ i ∈ Iio j, P.len i * slopes k P (thin P k d) i =
      residualCurve k d (P.lo j) := by
  have h := earn_hi P hk hd j
  rw [← Iio_insert,sum_insert (by simp),thin_mass,dif] at h
  linarith

omit [NeZero m] in
lemma interpolate (hk : k ≠ 0) {d : ℝ} (hd : 0 ≤ d) {j : Fin m} {x t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (he : x = (1-t)*P.lo j + t*P.hi j) :
    envelope P k d x = (1-t)*residualCurve k d (P.lo j) + t*residualCurve k d (P.hi j) := by
  rw [envelope,P.integral_cell _ ht hu he,earn_hi P hk hd,earn_lo P hk hd]

omit [NeZero m] in
lemma envelope_one (hk : k ≠ 0) {d} (hd : 0 ≤ d) (hd1 : d ≤ 1) : envelope P k d 1 = 1-d := by
  unfold envelope Grid.integral
  simp_rw [Grid.part_one,thin_mass,dif]
  rw [P.telescope_all]
  simp [residualCurve,zero_pow hk,hd,sub_nonneg.mpr hd1]

variable {T I Ω : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype Ω]

omit [NeZero m] in
lemma cap_line (W : Joint T (Fin m)) (D : Action T (Fin m) I)
    (s : Finset (Fin m)) (c : ℝ)
    (hl : ∀ g ∈ s, rate W D g ≤ c) (hr : ∀ g ∉ s, c ≤ rate W D g)
    (S : Finset T) :
    residualCurve (Fintype.card I) (refuse W D) (∑ g ∈ s, W.Q g) +
      c * ((∑ i ∈ S, W.q i) - ∑ g ∈ s, W.Q g) ≤ ∑ i ∈ S, direct W D i := by
  have h := cheapest (subQ_nn W S) (subQ_le W S) hl hr
  have eq : ∑ i ∈ S, direct W D i = ∑ g, subQ W S g * rate W D g := by
    simp_rw [factorization]
    rw [sum_comm]
    simp only [subQ,sum_mul]
  have eq' : ∑ g, subQ W S g = ∑ i ∈ S, W.q i := sum_comm
  rw [eq',← eq] at h
  refine le_trans (add_le_add_left ?_ _) h
  exact max_le (by linarith [knot W D s])
    (sum_nonneg fun g _ => mul_nonneg (W.Qnn _) (rate_nn W D _))

/-- No excluded-token assumption here. -/
theorem per_seed [Nonempty I] (W : Joint T (Fin m)) (D : Action T (Fin m) I)
    (S : Finset T) :
    envelope (induced W D) (Fintype.card I) (refuse W D) (∑ i ∈ S, W.q i)
      ≤ ∑ i ∈ S, direct W D i := by
  let k := Fintype.card I
  have h0 : 0 ≤ ∑ i ∈ S, W.q i := sum_nonneg fun i _ => W.qnn _
  have h1 : ∑ i ∈ S, W.q i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => W.qnn i)).trans_eq W.mass
  obtain ⟨j,t,ht,hu,he,_⟩ := (induced W D).witness k h0 h1
  let e := ranked W D
  have hm : Monotone (rate W D ∘ e) := Tuple.monotone_sort _
  have aux (s : Finset (Fin m)) (hl : ∀ i ∈ s, i ≤ j) (hr : ∀ i ∉ s, j ≤ i) :=
    cap_line W D (s.image e) (rate W D (e j))
      (fun g hg => by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
        exact hm (hl i hi))
      (fun g hg => by
        obtain ⟨i,rfl⟩ := e.surjective g
        exact hm (hr i (fun hi => hg (mem_image_of_mem _ hi)))) S
  have low := aux (Iio j) (fun _ h => (mem_Iio.mp h).le) (fun _ h => le_of_not_gt (mt mem_Iio.mpr h))
  have high := aux (Iic j) (fun _ h => mem_Iic.mp h) (fun _ h => (lt_of_not_ge (mt mem_Iic.mpr h)).le)
  rw [sum_image e.injective.injOn,he] at low high
  rw [interpolate _ Fintype.card_pos.ne' (refuse_nn W D) ht hu he]
  simp only [Grid.lo, Grid.hi,induced,e] at low high ⊢
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left high ht]

/-- Proposition 5 as equality of attainable deficits, for each fixed public
lottery including one atom. This also proves that the construction never
needs extra public randomness. -/
theorem attainable [Nonempty I] (L : Lottery Ω) (q p : Lottery T) (b : ℝ) :
    (∃ U : Protocol Ω T I m q.w, U.coin = L ∧ U.out = p.w ∧ 1-U.accept = b) ↔
    (∃ (R : Ω → Grid m) (d : Ω → ℝ),
      (∀ o, 0 ≤ d o ∧ d o ≤ 1) ∧ (∑ o, L.w o * d o) = b ∧
      ∀ S : Finset T, (∑ o, L.w o * envelope (R o) (Fintype.card I) (d o) (∑ i ∈ S, q.w i))
        ≤ ∑ i ∈ S, p.w i) := by
  constructor
  · rintro ⟨U,rfl,valid,rfl⟩
    refine ⟨U.grids, fun o => refuse (U.chan o) (U.rule o), ?_, ?_, ?_⟩
    · intro o
      have h := sum_nonneg (s := univ) (f := direct (U.chan o) (U.rule o))
        (fun i _ => picked_nn _ _ _)
      exact ⟨refuse_nn _ _,by linarith [balance (U.chan o) (U.rule o)]⟩
    · change U.missDirect = 1 - U.accept
      linarith [U.total]
    · intro S
      rw [← valid]
      unfold Protocol.out
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun o _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (U.coin.nn _)
      have h := per_seed (U.chan o) (U.rule o) S
      simp_rw [U.marg] at h
      exact h.trans (sum_le_sum fun i _ => le_add_of_nonneg_right (fallback_nn _ _ _))
  · rintro ⟨R,d,hd,rfl,h⟩
    let H (o) := thin (R o) (Fintype.card I) (d o)
    obtain ⟨U,hc,hv,ha⟩ := realize_rank L R H q p (I := I) h
    refine ⟨U,hc,hv,?_⟩
    have eq : U.accept = ∑ o, L.w o * (1 - d o) := by
      rw [ha]
      exact sum_congr rfl fun o _ => congrArg (L.w o * ·)
        (envelope_one (R o) Fintype.card_pos.ne' (hd o).1 (hd o).2)
    rw [eq]
    simp only [mul_sub, mul_one, sum_sub_distrib, L.mass]
    ring
