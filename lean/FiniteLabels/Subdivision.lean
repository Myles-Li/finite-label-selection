import FiniteLabels.Brackets

open Set MeasureTheory
noncomputable section
namespace FiniteLabels.Asymptotic

def inside (S : Finset ℝ) (u v : ℝ) := S.filter (· ∈ Ioo u v)

/-- A subdivision estimate for superadditive lower bounds with a charge
per piece. This will also be used with unit charge to count lengths. -/
lemma subdivide {a b C : ℝ} (S : Finset ℝ) (f : ℝ → ℝ → ℝ)
    (hc : 0 ≤ C) (add : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
      f u w = f u v + f v w)
    (base : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ t ∈ S, t ∉ Ioo u v) → f u v ≤ C)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    f u v ≤ ((inside S u v).card+1:ℝ)*C := by
  suffices ∀ n : ℕ, (inside S u v).card ≤ n → f u v ≤ (n+1:ℝ)*C from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    cases n with
    | zero =>
      intro h
      have hh (t) (ht : t ∈ S) (he : t ∈ Ioo u v) : False :=
        (Nat.not_lt_of_le h) (Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩⟩)
      simpa using base u v hu huv hv hh
    | succ n =>
      intro hn
      by_cases hz : (inside S u v).card = 0
      · exact (ih n (by omega) hu huv hv (by omega)).trans (by push_cast;nlinarith)
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hw
      have dis : Disjoint (inside S u w) (inside S w v) :=
        Finset.disjoint_left.mpr fun _ i j => (Finset.mem_filter.mp i).2.2.not_ge
          (Finset.mem_filter.mp j).2.1.le
      have hs : inside S u w ∪ inside S w v ⊆ (inside S u v).erase w := by
        intro t h
        rcases Finset.mem_union.mp h with g|g
        · obtain ⟨h0,h3,h4⟩ := Finset.mem_filter.mp g
          exact Finset.mem_erase.mpr ⟨h4.ne,Finset.mem_filter.mpr ⟨h0,h3,h4.trans h2⟩⟩
        · obtain ⟨h0,h3,h4⟩ := Finset.mem_filter.mp g
          exact Finset.mem_erase.mpr ⟨h3.ne',Finset.mem_filter.mpr ⟨h0,h1.trans h3,h4⟩⟩
      have he := Finset.card_le_card hs
      rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem hw] at he
      have hh : (inside S u w).card+(inside S w v).card ≤ n := by omega
      have hL := ih (inside S u w).card (by omega) hu h1.le (h2.le.trans hv) le_rfl
      have hR := ih (inside S w v).card (by omega) (hu.trans h1.le) h2.le hv le_rfl
      rw [add u w v hu h1.le h2.le hv]
      have hsum : ((inside S u w).card:ℝ)+(inside S w v).card ≤ n := by exact_mod_cast hh
      push_cast
      linarith only [hL,hR,mul_le_mul_of_nonneg_right hsum hc]

variable {m : ℕ} [NeZero m] (P : Grid m)
variable {a b E : ℝ}

lemma fixed_piece (n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (he : ∀ x ∈ UnitI, P.profile (n+2) x - x^(n+2) ≤ E) :
    density n a*(b-a) ≤ ((inside (marks P) a b).card+1:ℝ)*(2*Real.sqrt E) := by
  refine subdivide (a := a) (b := b) _ (fun u v => density n a * (v-u)) (by positivity)
    (fun _ _ _ _ _ _ _ => by ring) ?_ le_rfl hab le_rfl
  intro u v hu huv hv hole
  have h := bracket_lower P n ha hu (hv.trans hb) huv hole (x := (u+v)/2)
    (by linarith) (by linarith)
  have h' := h.trans (he _ ⟨by linarith,by linarith⟩)
  have he0 := le_trans (sub_nonneg.mpr (P.above (k := n+2) (by omega) zero_le_one
    le_rfl)) (he _ ⟨zero_le_one,le_rfl⟩)
  nlinarith [Real.sq_sqrt he0,Real.sqrt_nonneg E,nn n a]

lemma average_piece (n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (d : ℝ) (hd : 0 ≤ d) :
    (3*d^2*density n a*(b-a) -
      6*density n a*(∫ x in a..b, P.profile (n+2) x-x^(n+2))) ≤
        ((inside (marks P) a b).card+1:ℝ) * (2*d^3) := by
  let g (x : ℝ) := P.profile (n+2) x - x^(n+2)
  have cg : ContinuousOn g (Icc a b) :=
    ((P.profile_continuous (k := n+2) (by omega)).mono (Icc_subset_Icc ha hb)).sub
      (continuousOn_id.pow _)
  have hg {u v : ℝ} (hu : a ≤ u) (h : u ≤ v) (hv : v ≤ b) : IntervalIntegrable g volume u v :=
    (cg.mono (by rw [uIcc_of_le h];exact Icc_subset_Icc hu hv)).intervalIntegrable
  refine subdivide (a := a) (b := b) _ (fun u v =>
    3*d^2*density n a*(v-u)-6*density n a*(∫ x in u..v,g x)) (by positivity)
    ?_ ?_ le_rfl hab le_rfl
  · intro u v w hu h1 h2 hw
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg hu h1 (h2.trans hw))
      (hg (hu.trans h1) h2 hw)]; ring
  intro u v hu huv hv hole
  let p := density n a
  have hp : 0 ≤ p := nn n a
  let G (x : ℝ) := p^2*(x-u)*(v-x)
  have hG : Continuous G := by unfold G;fun_prop
  have hlow := intervalIntegral.integral_mono_on huv (hG.intervalIntegrable _ _) (hg hu huv hv)
      (fun x hx => bracket_lower P n ha hu (hv.trans hb) huv hole hx.1 hx.2)
  have hi : (∫ x in u..v,G x) = p^2*(v-u)^3/6 := by
    let c := (u+v)/2
    have he : G = fun x => p^2*(v-u)^2/4 + 0*(x-c)+(-p^2)*(x-c)^2 := by
      funext x;unfold G c;ring
    rw [he]
    have H := Saddle.quad_int (p^2*(v-u)^2/4) 0 (-p^2) c (v-u)
    rw [show c-(v-u)/2=u by unfold c;ring,show c+(v-u)/2=v by unfold c;ring] at H
    rw [H];ring
  rw [hi] at hlow
  have hc := mul_nonneg (sq_nonneg (p*(v-u)-d))
    (add_nonneg (mul_nonneg hp (sub_nonneg.mpr huv)) (show 0 ≤ 2*d by positivity))
  change 3*d^2*p*(v-u)-6*p*(∫ x in u..v,g x) ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_left hlow hp]
