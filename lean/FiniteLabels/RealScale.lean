import FiniteLabels.Strict

noncomputable section
open Set
namespace FiniteLabels.Peak
variable {m n j : ℕ} {c x w : ℝ} {f : ℝ → ℝ}

lemma grid_chord (P : Grid (m+1)) (n : ℕ) (t : Fin (m+1)) (ht : t ≠ 0)
    (hx : P.lo t ≤ x ∧ x ≤ P.hi t) :
    P.profile (n+1) x - x^(n+1) = err n (P.lo t) (P.hi t) x := by
  obtain ⟨u,hu,hv,he⟩ := P.weight hx
  rw [P.at_cell (Nat.succ_ne_zero n) hu hv he,Grid.chord,if_neg ht]
  rcases (P.bounds t).2.1.eq_or_lt with h|h
  · rw [h,err,sec];simp;ring
  · rw [err,sec]
    rw [show x-P.lo t = u*(P.hi t-P.lo t) by linarith,
      mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
    simp only [pow_succ]
    ring

namespace Route

variable (F : Route n m c f)
def gap (i : Fin (m+1)) := if i = 0 then F.node 0 else F.node i - F.node (i.val-1)
lemma gap_zero : F.gap 0 = F.node 0 := by simp [gap]
lemma gap_next (j : Fin m) : F.gap j.succ = F.node (j.val+1) - F.node j := by
  simp [gap]

lemma cumulative (j) : ∑ i ∈ Finset.Iic j, F.gap i = F.node j := by
  induction j using Fin.induction with
  | zero =>
    change ∑ i ∈ Finset.Iic (⊥ : Fin (m+1)), F.gap i = _
    rw [Finset.Iic_bot,Finset.sum_singleton]
    exact F.gap_zero
  | succ j ih =>
    have he : Finset.Iio j.succ = Finset.Iic j.castSucc := by
      ext i
      simp only [Finset.mem_Iio,Finset.mem_Iic,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ]
      omega
    rw [← Finset.Iio_insert,Finset.sum_insert (by simp),he,ih,F.gap_next,
      Fin.val_castSucc,Fin.val_succ,sub_add_cancel]

def toGrid (U : Route n m 1 f) : Grid (m+1) where
  len := U.gap
  nn i := by
    induction i using Fin.induction with
    | zero => rw [U.gap_zero]; exact U.first.le
    | succ i _ => rw [U.gap_next];exact sub_nonneg.mpr (U.step i i.isLt).le
  total := by
    have h := U.cumulative ⊤
    rw [Finset.Iic_top] at h
    exact h.trans U.last

lemma interpolate (U : Route n m 1 f) (hx : x ∈ UnitI) :
    loss (n+1) (asPoint U.toGrid) x = f x := by
  let P := U.toGrid
  obtain ⟨i,hl,hr⟩ := P.cover hx.1 hx.2
  change P.profile (n+1) x - x^(n+1) = f x
  have he (j) : P.hi j = U.node j := U.cumulative j
  induction i using Fin.induction with
  | zero =>
    rw [P.first_value (Nat.succ_ne_zero _) hx.1 hr,he]
    exact (U.flat _ ⟨hx.1,hr.trans_eq (he _)⟩).symm
  | succ i _ =>
    have hc : P.lo i.succ = U.node i := (P.next_lo (i := i.castSucc) rfl).trans (he _)
    rw [grid_chord P n _ (Fin.succ_ne_zero i) ⟨hl,hr⟩,hc,he,Fin.val_succ]
    exact (U.chord _ i.isLt _ ⟨hc.symm.trans_le hl,hr.trans_eq (he _)⟩).symm

/-- Normalization into the exact m+1 label space. -/
lemma normalize (F : Route n m c f) :
    ∃ p : Space (m+1), ∀ x ∈ UnitI, loss (n+1) p x * c^(n+1) = f (c*x) := by
  have hp := F.stop_pos
  have h : Route n m 1 (fun x => (1/c)^(n+1)*f (x/(1/c))) := by
    simpa only [one_div,inv_mul_cancel₀ hp.ne'] using F.scale (one_div_pos.mpr hp)
  refine ⟨asPoint h.toGrid, fun x hx => ?_⟩
  rw [h.interpolate hx,one_div,div_inv_eq_mul,mul_comm x,inv_pow]
  field_simp

end Route

/-- If all errors are below 1 at scale d, the j-th endpoint must fall short of c. -/
def Barrier (n j : ℕ) (c : ℝ) :=
  0 < c ∧ ∀ (m : ℕ) (P : Grid (m+1)) (d : ℝ), 0 < d →
    (∀ x ∈ UnitI, (P.profile (n+1) x - x^(n+1))*d^(n+1) < 1) →
    ∀ i : Fin (m+1), i.val = j → d*P.hi i < c

lemma barrier_start (n) : Barrier n 0 1 := by
  refine ⟨zero_lt_one,fun m P d hd he i hi => ?_⟩
  have hh := he 0 ⟨le_rfl,zero_le_one⟩
  rw [P.at_left (Nat.succ_ne_zero _),Grid.floorCost,zero_pow (Nat.succ_ne_zero _),sub_zero,
    ← mul_pow,mul_comm] at hh
  rw [show i = 0 from Fin.ext hi]
  exact lt_of_not_ge (fun h => hh.not_ge (one_le_pow₀ h))

lemma barrier_step {a : ℝ} (hn : 1 ≤ n) (h : Barrier n j a) (H : Crest n a c w) :
    Barrier n (j+1) c := by
  have hw := H.left.trans H.lo
  refine ⟨hw.trans H.hi,fun m P d hd he i hi => ?_⟩
  let u : Fin (m+1) := ⟨j,by omega⟩
  have hu := h.2 m P d hd he u rfl
  have hl := P.next_lo (i := u) (j := i) hi
  rw [← hl] at hu
  by_contra! hg
  have da := hu.trans H.lo
  have db := H.hi.trans_le hg
  have ha := (P.bounds i).1
  have w1 : w/d ∈ UnitI :=
    ⟨div_nonneg hw.le hd.le,(div_le_one hd).mpr (db.le.trans (mul_le_of_le_one_right hd.le
      (P.bounds i).2.2))⟩
  have hi' : i ≠ 0 := by intro ht;subst i;simp at hi
  have hew := he (w/d) w1
  have hlt : P.lo i < w/d := (lt_div_iff₀' hd).mpr da
  have hgt : w/d < P.hi i := (div_lt_iff₀' hd).mpr db
  rw [grid_chord P n i hi' ⟨hlt.le,hgt.le⟩,mul_comm,← err_scale n hd (hlt.trans hgt),
    mul_div_cancel₀ _ hd.ne'] at hew
  have use1 := err_drop hn (mul_nonneg hd.le ha) hu (H.lo.trans H.hi) H.hi
  have use2 := err_extend hn (mul_nonneg hd.le ha) (da.trans H.hi) hg da.le
  exact (lt_irrefl (1:ℝ)) (H.exact.symm.trans_lt ((use1.trans_le use2).trans hew))

theorem build (hn : 1 ≤ n) (m : ℕ) (hm : 2 ≤ m) :
    ∃ c, Barrier n m c ∧ Improving n m c := by
  induction m,hm using Nat.le_induction with
  | base =>
    obtain ⟨b,w,h⟩ := next_crest hn zero_lt_one
    obtain ⟨c,z,j⟩ := next_crest hn (h.left.trans (h.lo.trans h.hi))
    exact ⟨c,barrier_step hn (barrier_step hn (barrier_start n) h) j,initial_improvement hn h j⟩
  | succ i _ ih =>
    obtain ⟨a,h,him⟩ := ih
    obtain ⟨d,u,hd⟩ := next_crest hn h.1
    exact ⟨d,barrier_step hn h hd,enlarge hn him hd⟩

lemma fixed_barrier {s : ℝ} (h : Barrier n m c) (hf : Game (loss (m := m+1) (n+1)) s) :
    1 ≤ s*c^(n+1) := by
  by_contra! hh
  obtain ⟨p,hp⟩ := hf.1
  have hv := h.2 m (asGrid p) c h.1 (fun x hx =>
    (mul_le_mul_of_nonneg_right (hp x hx) (pow_nonneg h.1.le _)).trans_lt hh) ⊤ rfl
  have he : (asGrid p).hi ⊤ = 1 := by rw [Grid.hi,Finset.Iic_top,(asGrid p).total]
  rw [he,mul_one] at hv
  exact (lt_irrefl _ hv)
