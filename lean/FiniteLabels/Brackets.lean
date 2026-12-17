import FiniteLabels.Curvature

open Set
noncomputable section
namespace FiniteLabels.Asymptotic

variable {m k : ℕ} [NeZero m] (P : Grid m) {u v x a b : ℝ}

def marks := Finset.univ.image P.hi
omit [NeZero m] in
lemma mark_right (j) : P.hi j ∈ marks P :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

lemma mark_left (j : Fin m) : P.lo j = 0 ∨ P.lo j ∈ marks P := by
  by_cases h : j = 0
  · exact Or.inl (h ▸ P.first)
  have h0 : 0 < j.val := Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
  let i : Fin m := ⟨j.val-1,by omega⟩
  have eq : P.lo j = P.hi i := P.next_lo (by dsimp [i];omega)
  exact Or.inr (eq.symm ▸ mark_right P i)

lemma mark_end (hk : k ≠ 0) (hx : x ∈ marks P) : P.profile k x = x^k := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact P.right_value hk i

omit [NeZero m] in
lemma no_internal (j) {x : ℝ} (hx : x ∈ marks P) : x ≤ P.lo j ∨ P.hi j ≤ x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  rcases lt_trichotomy i j with h|h|h
  · exact Or.inl (P.before h)
  · exact Or.inr (by rw [h])
  · exact Or.inr ((P.before h).trans (P.bounds i).2.1)

lemma bracket_upper (n : ℕ) (h0 : 0 ∈ marks P) (hu : u ∈ marks P) (hv : v ∈ marks P)
    (hx : x ∈ UnitI) (hl : u ≤ x) (hr : x ≤ v) (hb : v ≤ b) :
    P.profile (n+2) x - x^(n+2) ≤ density n b ^2 * (x-u)*(v-x) := by
  by_cases he : x ∈ marks P
  · rw [mark_end P (by omega) he,sub_self]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr)
  obtain ⟨j,hj,hj'⟩ := P.cover hx.1 hx.2
  have ha : P.lo j ≤ x := hj
  have h1 : u ≤ P.lo j := (no_internal P j hu).resolve_right
    (fun h => he ((le_antisymm hl (hj'.trans h)) ▸ hu))
  have h2 : P.hi j ≤ v := (no_internal P j hv).resolve_left
    (fun h => he ((le_antisymm hr (h.trans hj)) ▸ hv))
  have hne : j ≠ 0 := by
    intro hz
    subst j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h0
    have h' : P.hi 0 ≤ P.hi i := by
      rcases (Fin.zero_le i).eq_or_lt with h|h
      · rw [h]
      · exact (P.before h).trans (P.bounds i).2.1
    have hx0 := le_antisymm (hj'.trans (h'.trans_eq hi)) hx.1
    exact he (hx0.symm ▸ h0)
  obtain ⟨t,ht,ht',eq⟩ := P.weight (j := j) (x := x) ⟨hj,hj'⟩
  rw [P.at_cell (by omega) ht ht' eq,Grid.chord,if_neg hne]
  have ⟨l,r,_⟩ := P.bounds j
  refine (upper_chord n l r (h2.trans hb) ht ht' eq).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h1) (sq_nonneg _))
    (sub_le_sub h2 le_rfl) (sub_nonneg.mpr hj') (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl))

lemma affine_cell (hk : k ≠ 0) (j : Fin m) (hl : P.lo j ≤ u) (hr : v ≤ P.hi j)
    (huv : u ≤ v) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.profile k ((1-t)*u+t*v) = (1-t)*P.profile k u + t*P.profile k v := by
  obtain ⟨s,hs,hs',es⟩ := P.weight (x := u) (j := j) ⟨hl,huv.trans hr⟩
  obtain ⟨w,hw,hw',ew⟩ := P.weight (x := v) (j := j) ⟨hl.trans huv,hr⟩
  let y := (1-t)*s+t*w
  have hy : 0 ≤ y := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hs) (mul_nonneg ht hw)
  have hy' : y ≤ 1 := by
    unfold y
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hs')]
  have ey : (1-t)*u+t*v = (1-y)*P.lo j+y*P.hi j := by rw [es,ew];unfold y;ring
  rw [P.at_cell hk hy hy' ey,P.at_cell hk hs hs' es,P.at_cell hk hw hw' ew]
  unfold Grid.chord y
  split <;> ring

lemma bracket_lower (n : ℕ) (ha : 0 ≤ a) (hl : a ≤ u) (hr : v ≤ 1) (huv : u ≤ v)
    (hole : ∀ y ∈ marks P, y ∉ Ioo u v) (h0 : u ≤ x) (h1 : x ≤ v) :
    density n a^2*(x-u)*(v-x) ≤ P.profile (n+2) x - x^(n+2) := by
  have h2 : n+2 ≠ 0 := by omega
  rcases huv.eq_or_lt with e|e
  · have ex : x = u := le_antisymm (h1.trans_eq e.symm) h0
    rw [ex,sub_self,mul_zero,zero_mul]
    exact sub_nonneg.mpr (P.above h2 (ha.trans hl) (huv.trans hr))
  obtain ⟨j,hj,hj'⟩ := P.cover (x := (u+v)/2) (by linarith) (by linarith)
  have hlow : P.lo j ≤ u := by
    rcases mark_left P j with h|h
    · linarith
    · exact le_of_not_gt fun g => hole _ h ⟨g,by linarith⟩
  have hhigh : v ≤ P.hi j :=
    le_of_not_gt fun g => hole _ (mark_right P j) ⟨by linarith,g⟩
  obtain ⟨t,ht,ht',he⟩ := weights h0 h1
  refine (lower_chord n ha hl huv ht ht' he).trans ?_
  have heq := affine_cell P h2 j hlow hhigh huv ht ht'
  rw [← he] at heq
  rw [heq]
  exact sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (P.above h2 (ha.trans hl) (huv.trans hr)) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (P.above h2 ((ha.trans hl).trans huv) hr) ht)) le_rfl
