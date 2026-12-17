import Init

/-!
Arithmetic certificates for the two-draw examples. No third-party imports.
A common denominator lets all knots be represented by integer lengths.
The reductions from probabilities to these arithmetic statements are in the paper.
-/
namespace FiniteLabels

/- Table 1. Index the five classes from 0. -/
def choose (label : Nat → Nat) (x y : Nat) : Nat :=
  if label x < label y then y else x

def outcomes (label : Nat → Nat) : List Nat :=
  (List.range 5).bind fun x => (List.range 5).map fun y => choose label x y

def counts (l : List Nat) : List Nat :=
  (List.range 5).map fun x => (l.filter fun i => i == x).length

def heads (i : Nat) := (i+1)/2
def tails (i : Nat) := i/2

set_option maxRecDepth 4096 in
theorem fair_coin :
  counts (outcomes heads) = [1,4,4,8,8] ∧
  counts (outcomes tails) = [2,2,6,6,9] ∧
  counts (outcomes heads ++ outcomes tails) = [3,6,10,14,17] := by decide

/- Section 6.3. Twice the first length and all remaining lengths are at most B.
For m = n+1 labels, B is twice the square root of the maximum error,
in the same length units. Empty and repeated cells are allowed. -/
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

def bounded (B : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ B ∧ bounded B xs

theorem tail_bound (B : Nat) (xs : List Nat) (h : bounded B xs) :
    total xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change x ≤ B ∧ bounded B xs at h
    have h' := ih h.2
    simp only [total,List.length_cons,Nat.succ_mul]
    omega

theorem fixed_lower (a B : Nat) (xs : List Nat) (h : 2*a ≤ B) (g : bounded B xs) :
    2*(a+total xs) ≤ (2*xs.length+1)*B := by
  have ht := tail_bound B xs g
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

def equalTail (b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => b :: equalTail b n

theorem fixed_attained (a n : Nat) :
    bounded (2*a) (equalTail (2*a) n) ∧
    (equalTail (2*a) n).length = n ∧
    a + total (equalTail (2*a) n) = (2*n+1)*a := by
  induction n with
  | zero => simp [equalTail,bounded,total]
  | succ n ih =>
    simp only [equalTail,bounded,List.length_cons,total]
    refine ⟨⟨Nat.le_refl _,ih.1⟩,congrArg Nat.succ ih.2.1,?_⟩
    have t := ih.2.2
    simp only [Nat.mul_succ,Nat.add_mul,Nat.one_mul] at t ⊢
    omega

/- Table 2. Use the coordinate x / (800*d), with d positive.
All heights below are scaled by (800*d)^2. A chord between a/800 and b/800
has scaled height (a+b)*x*d - a*b*d^2. -/
def profile (a b x d : Int) : Int :=
  if x ≤ a*d then (a*a)*(d*d)
  else if x ≤ b*d then (a+b)*(x*d)-(a*b)*(d*d)
  else (b+800)*(x*d)-(b*800)*(d*d)

def twiceLoss (x d : Int) : Int :=
  profile 112 420 x d + profile 192 548 x d - 2*(x*x)

theorem sq (x : Int) : 0 ≤ x*x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have a := Int.neg_nonneg_of_nonpos h
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg a a

theorem squareBound (x d c : Int) :
    2*c*(x*d) ≤ x*x + c*c*(d*d) := by
  have t := sq (x-c*d)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_left_comm x c d,
      Int.mul_assoc c d x,Int.mul_comm d x,
      Int.mul_assoc c d (c*d),Int.mul_left_comm d c d] at t
  rw [Int.mul_assoc 2 c,Int.mul_assoc c c]
  omega

theorem mixed_upper (x d : Int) (hd : 0 < d) :
    twiceLoss x d ≤ 2*24996*(d*d) := by
  have dd := sq d
  unfold twiceLoss profile
  by_cases a : x ≤ 112*d
  · have h : x ≤ 192*d := by omega
    rw [if_pos a,if_pos h]
    have t := sq x
    omega
  rw [if_neg a]
  by_cases b : x ≤ 192*d
  · have h : x ≤ 420*d := by omega
    rw [if_pos h,if_pos b]
    have t := squareBound x d 133
    omega
  rw [if_neg b]
  by_cases e : x ≤ 420*d
  · have h : x ≤ 548*d := by omega
    rw [if_pos e,if_pos h]
    have t := squareBound x d 318
    omega
  rw [if_neg e]
  by_cases f : x ≤ 548*d
  · rw [if_pos f]
    have t := squareBound x d 490
    omega
  rw [if_neg f]
  have t := squareBound x d 642
  omega

theorem mixed_attained : twiceLoss 318 1 = 2*24996 := by decide

theorem strict_gap : (24996 : Nat)*25 < 800*800 ∧
    (24996 : Nat)*160000 = 6249*800*800 := by decide

/- Two independent proposals with integer joint weights w i g on (token, label).
First and second are the two direct-action weights with common denominator T.
The double sum below includes both possible positions of the returned token.
The finite sums have indices 0,...,n-1. -/
def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

theorem addSum (n : Nat) (f g : Nat → Nat) :
    sigma n (fun i => f i + g i) = sigma n f + sigma n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sigma,ih]
    omega

theorem leftSum (a n : Nat) (f : Nat → Nat) :
    sigma n (fun i => a*f i) = a*sigma n f := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => simp only [sigma,ih,Nat.mul_add]

theorem flipSum (m n : Nat) (f : Nat → Nat → Nat) :
    sigma m (fun i => sigma n (f i)) = sigma n (fun j => sigma m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sigma]
    induction n with
    | zero => rfl
    | succ n ih => rw [sigma,Nat.add_zero]; exact ih
  | succ m ih =>
    simp only [sigma]
    rw [ih,addSum]

def rate (m : Nat) (Q : Nat → Nat) (first second : Nat → Nat → Nat) (g : Nat) :=
  sigma m (fun h => Q h * (first g h + second h g))

def direct (m : Nat) (row Q : Nat → Nat) (first second : Nat → Nat → Nat) :=
  sigma m (fun g => sigma m (fun h =>
    row g * (Q h * first g h) + row h * (Q g * second g h)))

theorem two_draw_factorization (m : Nat) (row Q : Nat → Nat)
    (first second : Nat → Nat → Nat) :
    direct m row Q first second =
    sigma m (fun g => row g * rate m Q first second g) := by
  unfold direct rate
  simp only [Nat.mul_add,addSum,leftSum]
  congr 1
  have t := flipSum m m (fun g h => row h * (Q g * second g h))
  simp only [leftSum] at t
  exact t

theorem termBound (f : Nat → Nat) (i n : Nat) (hi : i < n) : f i ≤ sigma n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sigma]
    by_cases h : i = n
    · rw [h]
      omega
    · have h' := ih (by omega)
      omega

/- The total law has denominator F. Target probabilities are P i / F.
The nonnegative residual is normalized by the total decline weight D.
For D=0 the direct weights already coincide with the target. -/
theorem completion (n m : Nat) (w : Nat → Nat → Nat)
    (first second : Nat → Nat → Nat) (P : Nat → Nat) (F : Nat)
    (mass : sigma n P = F)
    (capacity : ∀ i, i < n →
      sigma m (fun g => w i g *
        rate m (fun h => sigma n (fun j => w j h)) first second g) ≤ P i) :
    let Q := fun h => sigma n (fun j => w j h)
    let a := fun i => direct m (w i) Q first second
    let r := fun i => P i - a i
    let D := F - sigma n a
    sigma n r = D ∧
    (∀ i, i < n → a i + r i = P i) ∧
    (∀ i, i < n → a i * D + D * r i = P i * D) ∧
    (D = 0 → ∀ i, i < n → a i = P i) := by
  intro Q a r D
  have point : ∀ i, i < n → a i + r i = P i := by
    intro i hi
    have le : a i ≤ P i := by
      change direct m (w i) Q first second ≤ P i
      rw [two_draw_factorization]
      exact capacity i hi
    exact Nat.add_sub_of_le le
  have totals : ∀ k, k ≤ n → sigma k (fun i => a i + r i) = sigma k P := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [sigma,ih (by omega),point k (by omega)]
  have ht := totals n (Nat.le_refl n)
  rw [addSum,mass] at ht
  change sigma n a + sigma n r = F at ht
  have residual : sigma n r = D := by
    change sigma n r = F - sigma n a
    omega
  refine ⟨residual,point,?_,?_⟩
  · intro i hi
    rw [Nat.mul_comm D (r i),← Nat.add_mul,point i hi]
  · intro h i hi
    have a1 := termBound r i n hi
    rw [residual,h] at a1
    have a2 := point i hi
    omega

#print axioms fair_coin
#print axioms fixed_lower
#print axioms fixed_attained
#print axioms mixed_upper
#print axioms mixed_attained
#print axioms strict_gap
#print axioms two_draw_factorization
#print axioms completion

/- Extend the two-draw fair mixture by r identical ordinary cells of length 317.
   Heights are multiplied by four. For d>0 the normalized coordinate is
   x / ((800 + 317*r)*d). -/
def joined : Nat → Int → Int → Int
  | 0,x,d => 2*twiceLoss x d
  | r+1,x,d =>
      let a := (800+317*(r : Int))*d
      if x ≤ a then joined r x d else 4*((x-a)*(317*d-(x-a)))

theorem ordinaryCell (x h : Int) : 4*(x*(h-x)) ≤ h*h := by
  have ht := sq (h-2*x)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_left_comm h 2 x,
      Int.mul_assoc 2 x h,Int.mul_comm h x,
      Int.mul_assoc 2 x (2*x),Int.mul_left_comm x 2 x] at ht
  rw [Int.mul_sub]
  omega

theorem fair_all_budgets (r : Nat) (x d : Int) (hd : 0 < d) :
    joined r x d ≤ (317*d)*(317*d) := by
  induction r with
  | zero =>
    have h := mixed_upper x d hd
    have h2 := sq d
    rw [joined,Int.mul_assoc 317 d (317*d),Int.mul_left_comm d 317 d]
    omega
  | succ r ih =>
    rw [joined]
    dsimp only
    split
    · exact ih
    · exact ordinaryCell _ _

theorem below_any_fixed (a B d r : Nat) (xs : List Nat)
    (hd : 0 < d) (size : xs.length = 2+r)
    (len : a + total xs = (800+317*r)*d)
    (first : 2*a ≤ B) (rest : bounded B xs) : 317*d < B := by
  have t := fixed_lower a B xs first rest
  rw [len,size] at t
  by_cases h : B ≤ 317*d
  · have c := Nat.mul_le_mul_left (2*(2+r)+1) h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at t c
    rw [Nat.mul_left_comm r 317 d] at c
    omega
  · omega

#print axioms ordinaryCell
#print axioms fair_all_budgets
#print axioms below_any_fixed

/- Section 6.5. A common denominator D clears the normalized first derivatives.
   A/D bounds the first chord's left sensitivity divided by k.
   100*T is bounded by the integer U. The last sensitivity is at most W/(2D).
   These lemmas start AFTER the estimates on the power curve. -/
def region (A U D : Nat) : Prop :=
  (2*A ≤ D ∧ U ≤ 400) ∨ (100*A ≤ 69*D ∧ U ≤ 338) ∨
  (4*A ≤ 3*D ∧ U ≤ 306) ∨ (8*A ≤ 7*D ∧ U ≤ 295)

theorem middle_descent (A U D : Nat) (d : 0 < D) (h : region A U D) :
    A*U < 139*A+140*D := by
  rcases h with ⟨a,t⟩ | ⟨a,t⟩ | ⟨a,t⟩ | ⟨a,t⟩
  all_goals
    have h' := Nat.mul_le_mul_left A t
    omega

theorem last_descent (W D : Nat) (d : 0 < D)
    (h : W*W ≤ W*D + 18*(D*D)) : W < 5*D := by
  by_cases a : 5*D ≤ W
  · have u := Nat.mul_le_mul_right W a
    have v := Nat.mul_le_mul_right D a
    have x := Nat.mul_pos d d
    rw [Nat.mul_assoc,Nat.mul_comm D W] at u
    rw [Nat.mul_assoc] at v
    omega
  · omega

theorem threshold_certificate (A U W D : Nat) (d : 0 < D)
    (h : region A U D) (last : W*W ≤ W*D + 18*(D*D)) :
    U*D < (U+1)*D ∧ A*U < 139*A + 140*D ∧ W < 5*D := by
  rw [Nat.add_mul,Nat.one_mul]
  exact ⟨by omega,middle_descent A U D d h,last_descent W D d last⟩

/- Section 4.1. Label masses, action rates, subsets and seed weights are
   nonnegative integers in common units. All sums ignore out-of-range indices. -/
theorem sumMono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i<n → f i ≤ g i) :
    sigma n f ≤ sigma n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sigma,sigma]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem exclusion (m g : Nat) (row Q : Nat → Nat) (a b : Nat → Nat → Nat)
    (no : direct m row Q a b = 0) (idx : g<m) (has : 0<row g) :
    rate m Q a b g = 0 := by
  rw [two_draw_factorization] at no
  have t := termBound (fun j => row j * rate m Q a b j) g m idx
  rw [no] at t
  by_cases u : 0 < rate m Q a b g
  · have v := Nat.mul_pos has u
    exact (Nat.not_lt_of_ge t v).elim
  · omega

def cost (m : Nat) (count price : Nat → Nat) :=
  sigma m (fun j => count j * price j)

theorem fill_lowest (m b : Nat) (g w c : Nat → Nat)
    (same : sigma m g = sigma m w)
    (pivot : ∀ j, j<m → (c j ≤ b ∧ w j ≤ g j) ∨ (b ≤ c j ∧ g j ≤ w j)) :
    cost m g c ≤ cost m w c := by
  have t : sigma m (fun j => g j*c j + b*w j) ≤
           sigma m (fun j => w j*c j + b*g j) := by
    apply sumMono
    intro j hj
    rcases pivot j hj with ⟨h,u⟩ | ⟨h,u⟩
    · have x := Nat.mul_le_mul_left (g j-w j) h
      have l := congrArg (fun z => z*c j) (Nat.add_sub_of_le u)
      have r := congrArg (fun z => z*b) (Nat.add_sub_of_le u)
      simp only [Nat.add_mul] at l r
      rw [Nat.mul_comm b (w j),Nat.mul_comm b (g j)]
      omega
    · have x := Nat.mul_le_mul_left (w j-g j) h
      have l := congrArg (fun z => z*c j) (Nat.add_sub_of_le u)
      have r := congrArg (fun z => z*b) (Nat.add_sub_of_le u)
      simp only [Nat.add_mul] at l r
      rw [Nat.mul_comm b (w j),Nat.mul_comm b (g j)]
      omega
  rw [addSum,addSum,leftSum,leftSum,same] at t
  exact Nat.le_of_add_le_add_right t

/- g fills the sorted prefix up to the desired mass, w is the subset's actual
   allocation. The knot bounds are the all-labels-in-prefix event inequalities.
   For a flat first cell use its right height at both ends. -/
theorem one_seed_cut (m b : Nat) (g w c : Nat → Nat)
    (u v fL fR low high d : Nat)
    (same : sigma m g = sigma m w)
    (pivot : ∀ j, j<m → (c j ≤ b ∧ w j ≤ g j) ∨ (b ≤ c j ∧ g j ≤ w j))
    (left : fL ≤ low + d) (right : fR ≤ high + d)
    (affine : u*low+v*high = (u+v)*cost m g c) :
    u*fL+v*fR ≤ (u+v)*(cost m w c + d) := by
  have a := Nat.mul_le_mul_left u left
  have e := Nat.mul_le_mul_left v right
  have h := Nat.mul_le_mul_left (u+v) (fill_lowest m b g w c same pivot)
  rw [Nat.mul_add] at a e ⊢
  rw [Nat.add_mul u v d]
  omega

/- Both a protocol and a partition lottery may have arbitrary finite support.
   Only their total direct mass on the subset must obey the target cap. -/
theorem public_cut (n p : Nat) (seed profile mass miss : Nat → Nat)
    (cap : cost n seed mass ≤ p)
    (per : ∀ i, i<n → profile i ≤ mass i + miss i) :
    cost n seed profile ≤ p + cost n seed miss := by
  have t := sumMono n (fun i => seed i * profile i)
    (fun i => seed i * mass i + seed i * miss i)
    (fun i hi => by dsimp only; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (per i hi))
  rw [addSum] at t
  exact Nat.le_trans t (Nat.add_le_add_right cap _)

#print axioms middle_descent
#print axioms last_descent
#print axioms threshold_certificate
#print axioms sumMono
#print axioms exclusion
#print axioms fill_lowest
#print axioms one_seed_cut
#print axioms public_cut

/- Section 6.6. The dual certificate after clearing denominators. N is the
   right endpoint, v is the atom at zero, and the other test masses are wt.
   The lower hinge is exact above the first knot. -/
def loss (N a b x : Int) : Int :=
  if x ≤ a then a*a-x*x else if x ≤ b then (x-a)*(b-x) else (x-b)*(N-x)

def hinge (N a b x : Int) : Int :=
  (x-b)*(N-x) + (N-a)*(if x≤b then b-x else 0)

theorem hinge_lower (N a b x : Int) (ab : a≤b) (ha : 0≤a) :
    hinge N a b x ≤ loss N a b x := by
  unfold hinge loss
  by_cases h : x ≤ b
  · rw [if_pos h]
    split
    · have hv := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ a+b by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_comm] at hv ⊢
      omega
    · simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm]
      omega
  · rw [if_neg h,if_neg (by omega : ¬x≤a)]
    simp [h]

def isum : Nat → (Nat → Int) → Int
  | 0,_ => 0
  | n+1,f => isum n f + f n

theorem isumAdd (n : Nat) (f g : Nat → Int) :
    isum n (fun i => f i + g i) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum,ih]; omega

theorem isumMul (n : Nat) (a : Int) (f : Nat → Int) :
    isum n (fun i => a*f i) = a*isum n f := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum,ih,Int.mul_add]

theorem isumMono (n : Nat) (f g : Nat → Int) (h : ∀ i, i<n → f i ≤ g i) :
    isum n f ≤ isum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [isum,isum]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

def average (n : Nat) (wt : Nat → Int) (f : Int → Int) (x : Nat → Int) :=
  isum n (fun i => wt i * f (x i))

theorem expansion (n : Nat) (wt x : Nat → Int) (N a b l : Int) :
    average n wt (hinge N a b) x =
    average n wt (fun z => (z-l)*(N-z)) x +
    (l-b)*average n wt (fun z => N-z) x +
    (N-a)*average n wt (fun z => if z≤b then b-z else 0) x := by
  unfold average
  rw [← isumMul, ← isumMul, ← isumAdd, ← isumAdd]
  apply congrArg (isum n)
  funext i
  dsimp only [hinge]
  rw [Int.mul_add,Int.mul_left_comm (N-a) (wt i),Int.mul_left_comm (l-b) (wt i)]
  rw [← Int.mul_add (wt i) ((x i-l)*(N-x i)),← Int.add_mul]
  rw [show x i-l+(l-b)=x i-b by omega]

theorem square_identity (N a b l D v t : Int)
    (h : (b-l)*D = v*(t*(2*N-t))) :
    v*(a*a)+(l-b)*D+(N-a)*(2*(v*t)) = v*((a-t)*(a-t)) := by
  have e : (l-b)*D = -(v*(t*(2*N-t))) := by
    rw [← h,Int.sub_mul,Int.sub_mul]
    omega
  rw [e,show (2:Int)=1+1 by decide]
  simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem dual_knot (n : Nat) (wt x : Nat → Int) (N a b l v t : Int)
    (ha : 0≤a) (ab : a≤b) (hv : 0≤v) (pos : ∀ i, i<n → 0≤wt i)
    (moment : (b-l)*average n wt (fun z => N-z) x = v*(t*(2*N-t)))
    (contact : average n wt (fun z => if z≤b then b-z else 0) x = 2*(v*t)) :
    average n wt (fun z => (z-l)*(N-z)) x ≤
      v*(a*a)+average n wt (loss N a b) x := by
  have hl : average n wt (hinge N a b) x ≤ average n wt (loss N a b) x :=
    isumMono n _ _ (fun i hi =>
      Int.mul_le_mul_of_nonneg_left (hinge_lower N a b (x i) ab ha) (pos i hi))
  rw [expansion n wt x N a b l, contact] at hl
  have he := square_identity N a b l _ v t moment
  have hs := Int.mul_nonneg hv (sq (a-t))
  omega

#print axioms hinge_lower
#print axioms isumAdd
#print axioms isumMul
#print axioms isumMono
#print axioms expansion
#print axioms square_identity
#print axioms dual_knot

/- For the rational lower witness, b can lie between successive test
   coordinates. Interpolate the two endpoint square bounds, not the loss
   with its moving breakpoint at a. -/
theorem endpoint_gap (n : Nat) (wt x : Nat → Int) (N a b l v t : Int)
    (hv : 0≤v)
    (moment : (b-l)*average n wt (fun z => N-z) x = v*(t*(2*N-t)))
    (contact : average n wt (fun z => if z≤b then b-z else 0) x = 2*(v*t)) :
    average n wt (fun z => (z-l)*(N-z)) x ≤ v*(a*a)+average n wt (hinge N a b) x := by
  rw [expansion n wt x N a b l,contact]
  have he := square_identity N a b l _ v t moment
  have hs := Int.mul_nonneg hv (sq (a-t))
  omega

theorem hinge_segment (N a b p q x : Int) (h : p≤b) (k : b≤q)
    (out : x≤p ∨ q≤x) :
    (q-p)*hinge N a b x = (q-b)*hinge N a p x + (b-p)*hinge N a q x := by
  unfold hinge
  rcases out with e|e
  · rw [if_pos e,if_pos (show x≤q by omega),if_pos (show x≤b by omega)]
    simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  · have z : ∀ r : Int, r≤x → (if x≤r then r-x else 0) = 0 := by
      intro r g
      split <;> omega
    rw [z b (by omega),z p (by omega),z q e]
    simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem dual_interval (n : Nat) (wt x : Nat → Int) (N a b p q l v r s : Int)
    (ha : 0≤a) (ab : a≤b) (hv : 0≤v) (pos : ∀ i, i<n → 0≤wt i)
    (hp : p≤b) (hq : b≤q) (pq : p<q) (gap : ∀ i,i<n → x i≤p ∨ q≤x i)
    (m1 : (p-l)*average n wt (fun z => N-z) x = v*(r*(2*N-r)))
    (m2 : (q-l)*average n wt (fun z => N-z) x = v*(s*(2*N-s)))
    (c1 : average n wt (fun z => if z≤p then p-z else 0) x = 2*(v*r))
    (c2 : average n wt (fun z => if z≤q then q-z else 0) x = 2*(v*s)) :
    average n wt (fun z => (z-l)*(N-z)) x ≤ v*(a*a)+average n wt (loss N a b) x := by
  have hl : average n wt (hinge N a b) x ≤ average n wt (loss N a b) x :=
    isumMono n _ _ (fun i hi =>
      Int.mul_le_mul_of_nonneg_left (hinge_lower N a b (x i) ab ha) (pos i hi))
  have line : (q-b)*average n wt (hinge N a p) x + (b-p)*average n wt (hinge N a q) x ≤
              (q-p)*average n wt (hinge N a b) x := by
    unfold average
    rw [← isumMul,← isumMul,← isumMul,← isumAdd]
    apply isumMono
    intro i hi
    dsimp only
    rw [Int.mul_left_comm (q-b) (wt i),Int.mul_left_comm (b-p) (wt i),
        Int.mul_left_comm (q-p) (wt i),← Int.mul_add,hinge_segment N a b p q (x i) hp hq (gap i hi)]
    exact Int.le_refl _
  have t1 := Int.mul_le_mul_of_nonneg_left (endpoint_gap n wt x N a p l v r hv m1 c1)
    (show 0≤q-b by omega)
  have t2 := Int.mul_le_mul_of_nonneg_left (endpoint_gap n wt x N a q l v s hv m2 c2)
    (show 0≤b-p by omega)
  have R : average n wt (fun z => (z-l)*(N-z)) x ≤ v*(a*a)+average n wt (hinge N a b) x := by
    by_cases small : v*(a*a)+average n wt (hinge N a b) x < average n wt (fun z => (z-l)*(N-z)) x
    · have hlt := Int.mul_lt_mul_of_pos_left small (show 0<q-p by omega)
      rw [Int.mul_add,Int.sub_mul,Int.sub_mul,Int.sub_mul] at t1 t2 hlt
      rw [Int.sub_mul,Int.sub_mul,Int.sub_mul] at line
      omega
    · omega
  omega

#print axioms endpoint_gap
#print axioms hinge_segment
#print axioms dual_interval

/- The test weights are supported in [l,h]. Below l or above h, the
   corresponding endpoint hinge still bounds the true error from below. -/
theorem hinge_eq_middle (N a h x : Int) (xh : x≤h) :
    hinge N a h x = (x-a)*(h-x) := by
  unfold hinge
  rw [if_pos xh]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

theorem clamp_hinge (N a b t x : Int) (ha : 0≤a) (ab : a≤b) (x0 : 0≤x) (xn : x≤N)
    (caseBound : (b≤t ∧ t≤x) ∨ (x≤t ∧ t≤b)) :
    hinge N a t x ≤ loss N a b x := by
  rcases caseBound with ⟨bt,tx⟩ | ⟨xt,tb⟩
  · have h0 : (if x≤t then t-x else 0) = 0 := by split <;> omega
    have h1 : (if x≤b then b-x else 0) = 0 := by split <;> omega
    have y := hinge_lower N a b x ab ha
    unfold hinge at y ⊢
    rw [h0]
    rw [h1] at y
    have v := Int.mul_le_mul_of_nonneg_right (show x-t≤x-b by omega) (show 0≤N-x by omega)
    omega
  · rw [hinge_eq_middle N a t x xt]
    unfold loss
    by_cases h : x≤a
    · rw [if_pos h]
      have hn := Int.mul_nonneg (show 0≤a-x by omega) (show 0≤t-x by omega)
      have hp := Int.mul_nonneg (show 0≤a-x by omega) (show 0≤a+x by omega)
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_comm] at hn hp ⊢
      omega
    · rw [if_neg h,if_pos (by omega : x≤b)]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem dual_outside (n : Nat) (wt x : Nat → Int) (N a b l v t y : Int)
    (ha : 0≤a) (ab : a≤b) (hv : 0≤v) (pos : ∀ i, i<n → 0≤wt i)
    (support : ∀ i,i<n → 0≤x i ∧ x i≤N ∧ ((b≤t ∧ t≤x i) ∨ (x i≤t ∧ t≤b)))
    (moment : (t-l)*average n wt (fun z => N-z) x = v*(y*(2*N-y)))
    (contact : average n wt (fun z => if z≤t then t-z else 0) x = 2*(v*y)) :
    average n wt (fun z => (z-l)*(N-z)) x ≤ v*(a*a)+average n wt (loss N a b) x := by
  have u := endpoint_gap n wt x N a t l v y hv moment contact
  have w : average n wt (hinge N a t) x ≤ average n wt (loss N a b) x :=
    isumMono n _ _ (fun i hi =>
      Int.mul_le_mul_of_nonneg_left
        (clamp_hinge N a b t (x i) ha ab (support i hi).1 (support i hi).2.1 (support i hi).2.2)
        (pos i hi))
  omega

/- The integrated first-region excess is x²/(48 A²) times
   24 A l - 48 A² + (8 A + 4) x - x² in unit coordinates.
   N clears the denominator. -/
theorem initial_bracket (N A l x : Int) (ha : 0≤A) (hn : 0≤N)
    (left : 12*l=3*N+5*A) (size : N≤3*A) (hx : x≤A) :
    24*(A*l)-48*(A*A)+8*(A*x)+4*(N*x)-x*x ≤ 0 := by
  have u := congrArg (fun z => A*z) left
  have v := Int.mul_le_mul_of_nonneg_left size ha
  have s := Int.mul_le_mul_of_nonneg_left hx ha
  have t := Int.mul_le_mul_of_nonneg_left hx hn
  have p := sq x
  dsimp only at u
  rw [Int.mul_left_comm A 12 l,Int.mul_add,Int.mul_left_comm A 3 N,Int.mul_left_comm A 5 A] at u
  rw [Int.mul_left_comm A 3 A] at v
  rw [Int.mul_comm N A] at t
  omega

/- On each interval of length d where the profile is affine, let V
   be the quadratic gap at the midpoint. Its integral is dV + d³/12. -/
theorem interval_cost (d V : Int) (hd : 0≤d) (hv : 0≤V) :
    d*d*d ≤ 12*(d*V)+d*d*d := by
  have h := Int.mul_nonneg hd hv
  omega

#print axioms hinge_eq_middle
#print axioms clamp_hinge
#print axioms dual_outside
#print axioms initial_bracket
#print axioms interval_cost

/- Package the endpoint and interpolation arguments for a complete test.
   There are n+1 nonzero-coordinate atoms. The test coordinates are
   increasing. Their moment/contact equations are verified independently
   on rational examples by checks/saddle.py. -/
theorem bracket (n : Nat) (x : Nat → Int) (b : Int)
    (lo : x 0 < b) (hi : b < x n) : ∃ j, j<n ∧ x j ≤ b ∧ b ≤ x (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : b < x n
    · obtain ⟨j,hj,t⟩ := ih h
      exact ⟨j,by omega,t⟩
    · exact ⟨n,by omega,by omega,by omega⟩

theorem dual_all (n : Nat) (wt x t : Nat → Int) (N v : Int)
    (hv : 0≤v) (pos : ∀ i, i≤n → 0≤wt i)
    (bounds : 0≤x 0 ∧ x n≤N)
    (sorted : ∀ i j, i<j → j≤n → x i < x j)
    (moment : ∀ i, i≤n → (x i-x 0)*average (n+1) wt (fun z => N-z) x =
      v*(t i*(2*N-t i)))
    (contact : ∀ i, i≤n → average (n+1) wt (fun z => if z≤x i then x i-z else 0) x =
      2*(v*t i)) :
    ∀ a b : Int, 0≤a → a≤b → b≤N →
      average (n+1) wt (fun z => (z-x 0)*(N-z)) x ≤
      v*(a*a)+average (n+1) wt (loss N a b) x := by
  intro a b ha ab _
  have nonneg : ∀ i, i<n+1 → 0≤wt i := fun i hi => pos i (by omega)
  have inside : ∀ i, i<n+1 → x 0≤x i ∧ x i≤x n := by
    intro i hi
    constructor
    · by_cases h : i = 0
      · rw [h]; omega
      · have u := sorted 0 i (by omega) (by omega)
        omega
    · by_cases h : i = n
      · rw [h]; omega
      · have u := sorted i n (by omega) (by omega)
        omega
  by_cases left : b≤x 0
  · apply dual_outside (n+1) wt x N a b (x 0) v (x 0) (t 0) ha ab hv nonneg _
      (moment 0 (by omega)) (contact 0 (by omega))
    intro i hi
    have h := inside i hi
    omega
  by_cases right : x n≤b
  · apply dual_outside (n+1) wt x N a b (x 0) v (x n) (t n) ha ab hv nonneg _
      (moment n (by omega)) (contact n (by omega))
    intro i hi
    have h := inside i hi
    omega
  obtain ⟨j,hj,u,w⟩ := bracket n x b (by omega) (by omega)
  apply dual_interval (n+1) wt x N a b (x j) (x (j+1)) (x 0) v (t j) (t (j+1))
    ha ab hv nonneg u w (sorted j (j+1) (by omega) (by omega)) _
    (moment j (by omega)) (moment (j+1) (by omega)) (contact j (by omega)) (contact (j+1) (by omega))
  intro i hi
  by_cases small : i < j
  · have h := sorted i j small (by omega)
    omega
  by_cases big : j+1<i
  · have h := sorted (j+1) i big (by omega)
    omega
  have c : i=j ∨ i=j+1 := by omega
  rcases c with c|c <;> rw [c] <;> omega

/- Lower bounds pass to any nonnegative finite seed mixture, before division
   by the total seed mass. -/
theorem mix_bound (s : Nat) (w values : Nat → Int) (K : Int)
    (pos : ∀ j, j<s → 0≤w j) (h : ∀ j, j<s → K≤values j) :
    K * isum s w ≤ isum s (fun j => w j * values j) := by
  rw [← isumMul]
  apply isumMono
  intro j hj
  dsimp only
  rw [Int.mul_comm K]
  exact Int.mul_le_mul_of_nonneg_left (h j hj) (pos j hj)

#print axioms bracket
#print axioms dual_all
#print axioms mix_bound

/- A concrete lower certificate with no assumed moments. The knots
   a/(2304*d), b/(2304*d) cover every rational pair in the simplex. -/
def coord9 (i : Nat) : Int :=
  [896,1037,1172,1301,1424,1541,1652,1757,1856].getD i 0
def weight9 (i : Nat) : Int :=
  [188053145280,8357917568,9135398272,10026656640,11055031680,
   12250170240,13650189696,15304758144,205657687560].getD i 0
def mark9 (i : Nat) : Int := 96*i
def zero9 : Int := 138101528565
def total9 : Int := zero9+isum 9 weight9
def const9 : Int := average 9 weight9 (fun z => (z-coord9 0)*(2304-z)) coord9
def X9 (d : Int) (i : Nat) := d*coord9 i

theorem exact9 :
    total9 = 611592483645 ∧
    107136*const9=4025*(2304*2304)*total9 ∧
    (∀ i : Fin 9, 0 ≤ weight9 i.val) ∧
    (∀ i j : Fin 9, i.val < j.val → coord9 i.val < coord9 j.val) ∧
    (∀ i : Fin 9, (coord9 i.val-coord9 0)*average 9 weight9 (fun z => 2304-z) coord9 =
       zero9*(mark9 i.val*(2*2304-mark9 i.val))) ∧
    (∀ i : Fin 9, average 9 weight9 (fun z => if z≤coord9 i.val then coord9 i.val-z else 0)
       coord9 = 2*(zero9*mark9 i.val)) := by decide

theorem scaleAvg (n : Nat) (wt x : Nat → Int) (f g : Int → Int) (d e : Int)
    (h : ∀ z, f (d*z)=e*g z) :
    average n wt f (fun i => d*x i) = e * average n wt g x := by
  unfold average
  rw [← isumMul]
  apply congrArg (isum n)
  funext i
  dsimp only
  rw [h,Int.mul_left_comm e]

theorem scaled9 (d : Int) (hd : 0<d) :
    ∀ a b : Int, 0≤a → a≤b → b≤d*2304 →
      (d*d)*const9 ≤ zero9*(a*a)+average 9 weight9 (loss (d*2304) a b) (X9 d) := by
  obtain ⟨_,_,pos,sorted,m1,m2⟩ := exact9
  have h0 : average 9 weight9 (fun z => (z-X9 d 0)*(d*2304-z)) (X9 d) = (d*d)*const9 := by
    apply scaleAvg
    intro z
    unfold X9
    rw [← Int.mul_sub,← Int.mul_sub]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [← h0]
  apply dual_all 8 weight9 (X9 d) (fun i => d*mark9 i) (d*2304) zero9
  · decide
  · intro i hi
    exact pos ⟨i,by omega⟩
  · change 0 ≤ d*896 ∧ d*1856 ≤ d*2304
    omega
  · intro i j hij hj
    exact Int.mul_lt_mul_of_pos_left (sorted ⟨i,by omega⟩ ⟨j,by omega⟩ hij) hd
  · intro i hi
    have t : average 9 weight9 (fun z => d*2304-z) (X9 d) =
        d*average 9 weight9 (fun z => 2304-z) coord9 := by
      apply scaleAvg
      intro z
      rw [Int.mul_sub]
    have orig := m1 ⟨i,by omega⟩
    dsimp only at orig ⊢
    rw [t]
    unfold X9
    rw [← Int.mul_sub,Int.mul_left_comm 2 d,← Int.mul_sub]
    calc
      _ = d*d*((coord9 i-coord9 0)*average 9 weight9 (fun z => 2304-z) coord9) := by
        simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = _ := by rw [orig]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  · intro i hi
    have t : average 9 weight9 (fun z => if z≤X9 d i then X9 d i-z else 0) (X9 d) =
        d*average 9 weight9 (fun z => if z≤coord9 i then coord9 i-z else 0) coord9 := by
      apply scaleAvg
      intro z
      unfold X9
      by_cases h : z≤coord9 i
      · rw [if_pos h,if_pos (Int.mul_le_mul_of_nonneg_left h (by omega : 0≤d)),Int.mul_sub]
      · have ne : ¬d*z ≤ d*coord9 i := fun w => h (Int.le_of_mul_le_mul_left w hd)
        rw [if_neg h,if_neg ne,Int.mul_zero]
    have orig := m2 ⟨i,by omega⟩
    dsimp only at orig ⊢
    rw [t,orig]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem rational_lower (d a b : Int) (hd : 0<d) (ha : 0≤a) (hab : a≤b) (hb : b≤d*2304) :
    4025*((d*2304)*(d*2304))*total9 ≤
    107136*(zero9*(a*a)+average 9 weight9 (loss (d*2304) a b) (X9 d)) := by
  have t := Int.mul_le_mul_of_nonneg_left (scaled9 d hd a b ha hab hb)
    (show (0:Int)≤107136 by decide)
  rw [Int.mul_left_comm 107136 (d*d),exact9.2.1] at t
  have eq : 4025*((d*2304)*(d*2304))*total9 = d*d*(4025*(2304*2304)*total9) := by
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [eq]
  exact t

#print axioms exact9
#print axioms scaleAvg
#print axioms scaled9
#print axioms rational_lower

/- Upper witness. A line with coefficients c and g is updated when x
   crosses a knot. The boolean checker tests every resulting quadratic,
   including its vertex even when the vertex lies outside the interval. -/
abbrev Cells := List (Int × Int)
def rises (d x : Int) : Cells → Int
  | [] => 0
  | (p,w)::xs => d*w*(if x≤d*p then 0 else x-d*p)+rises d x xs
def checked (S E p c g : Int) : Cells → Bool
  | [] => decide (4*S*c+g*g ≤ 4*S*E)
  | (t,w)::xs =>
    decide (4*S*c+g*g ≤ 4*S*E ∧ p≤t) && checked S E t (c-t*w) (g+w) xs

theorem below_first (S E p c g d x : Int) (hd : 0<d) (h : x≤d*p)
    (xs : Cells) (ok : checked S E p c g xs = true) : rises d x xs = 0 := by
  induction xs generalizing p c g with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨t,w⟩ := z
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h1 := Int.mul_le_mul_of_nonneg_left ok.1.2 (show 0≤d by omega)
    have le : x≤d*t := by omega
    rw [rises,if_pos le,ih t (c-t*w) (g+w) le ok.2]
    simp

theorem line_bound (S E c g d x : Int) (hS : 0<S)
    (h : 4*S*c+g*g ≤ 4*S*E) : c*(d*d)+g*(x*d) ≤ E*(d*d)+S*(x*x) := by
  have t := Int.mul_le_mul_of_nonneg_right h (sq d)
  have s := sq (2*S*x-g*d)
  have q : 4*S*(c*(d*d)+g*(x*d)) ≤ 4*S*(E*(d*d)+S*(x*x)) := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at s
    have eq : (4:Int) = 2*2 := by decide
    rw [eq] at t ⊢
    simp only [show (2:Int)=1+1 by decide,Int.one_mul,Int.mul_one,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at t s ⊢
    omega
  exact Int.le_of_mul_le_mul_left q (by omega)

theorem scan_bound (S E p c g d x : Int) (hS : 0<S) (hd : 0<d)
    (xs : Cells) (ok : checked S E p c g xs = true) :
    c*(d*d)+g*(x*d)+rises d x xs ≤ E*(d*d)+S*(x*x) := by
  induction xs generalizing p c g with
  | nil =>
    simp only [checked,decide_eq_true_eq] at ok
    rw [rises,Int.add_zero]
    exact line_bound S E c g d x hS ok
  | cons z zs ih =>
    obtain ⟨t,w⟩ := z
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : x≤d*t
    · rw [rises,if_pos h,below_first S E t (c-t*w) (g+w) d x hd h zs ok.2]
      simp only [Int.mul_zero,Int.add_zero]
      exact line_bound S E c g d x hS ok.1.1
    · have next := ih t (c-t*w) (g+w) ok.2
      rw [rises,if_neg h]
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_mul,Int.mul_add] at next ⊢
      omega

def startCost : Cells → Int
  | [] => 0
  | (a,_)::xs => a*a+startCost xs
def countCells : Cells → Int
  | [] => 0
  | _::xs => 1+countCells xs
def firstJumps (xs : Cells) := xs.map (fun z => (z.1,z.1+z.2))
def lastJumps (N : Int) (xs : Cells) := xs.map (fun z => (z.2,N-z.1))
def ordered (N : Int) : Cells → Bool
  | [] => true
  | (a,b)::xs => decide (0≤a ∧ a≤b ∧ b≤N) && ordered N xs
def sumLoss (N d x : Int) : Cells → Int
  | [] => 0
  | (a,b)::xs => loss (d*N) (d*a) (d*b) x + sumLoss N d x xs

theorem two_hinges (N a b x : Int) (h : a≤b) :
    loss N a b x = a*a-x*x + (a+b)*(if x≤a then 0 else x-a) +
                               (N-a)*(if x≤b then 0 else x-b) := by
  unfold loss
  by_cases l : x≤a
  · simp [l,show x≤b by omega]
  rw [if_neg l,if_neg l]
  split <;> simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_zero] <;> omega

theorem rises_append (d x : Int) (u v : Cells) :
    rises d x (u++v)=rises d x u+rises d x v := by
  induction u with
  | nil => simp [rises]
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    change rises d x ((a,b)::(zs++v)) = _
    simp only [rises,ih,Int.add_assoc]

theorem expand_loss (N d x : Int) (hd : 0<d) (xs : Cells) (ok : ordered N xs=true) :
    sumLoss N d x xs =
    startCost xs*(d*d)-countCells xs*(x*x)+rises d x (firstJumps xs)+rises d x (lastJumps N xs) := by
  induction xs with
  | nil => simp [startCost,countCells,firstJumps,lastJumps,rises,sumLoss]
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [sumLoss,two_hinges _ _ _ _ (Int.mul_le_mul_of_nonneg_left ok.1.2.1 (by omega : 0≤d)),ih ok.2]
    change _ = (a*a + startCost zs)*(d*d)-(1+countCells zs)*(x*x) +
      rises d x ((a,a+b)::firstJumps zs) + rises d x ((b,N-a)::lastJumps N zs)
    simp only [rises]
    rw [← Int.mul_add d a b,← Int.mul_sub d N a]
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    have t : d*a*(d*a)=a*a*(d*d) := by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    rw [t]
    omega

#print axioms below_first
#print axioms line_bound
#print axioms scan_bound
#print axioms two_hinges
#print axioms rises_append
#print axioms expand_loss

def rules32 : Cells := [
   (5376,407339), (16128,423171), (26880,438835), (37632,454331),
   (48384,469659), (59136,484819), (69888,499811), (80640,514635),
   (91392,529291), (102144,543779), (112896,558099), (123648,572251),
   (134400,586235), (145152,600051), (155904,613699), (166656,627179),
   (177408,640491), (188160,653635), (198912,666611), (209664,679419),
   (220416,692059), (231168,704531), (241920,716835), (252672,728971),
   (263424,740939), (274176,752739), (284928,764371), (295680,775835),
   (306432,787131), (317184,798259), (327936,809219), (338688,820011)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem check32 :
    ordered 1024000 rules32 = true ∧ countCells rules32 = 32 ∧
    checked 32 1263287206280 0 (startCost rules32) 0
       (firstJumps rules32 ++ lastJumps 1024000 rules32) = true := by decide

theorem rational_upper (d x : Int) (hd : 0<d) :
    sumLoss 1024000 d x rules32 ≤ 1263287206280*(d*d) := by
  obtain ⟨ok,count,h⟩ := check32
  have u := scan_bound _ _ _ _ _ d x (by decide : (0:Int)<32) hd _ h
  rw [rises_append,Int.zero_mul] at u
  rw [expand_loss _ _ _ hd rules32 ok,count]
  omega

#print axioms check32
#print axioms rational_upper

/- A game-level consequence for arbitrary finite mixtures. The seed and knot
   denominators can be cleared independently. The pure test x is from
   {0} plus the nine displayed coordinates, rather than an average test. -/
theorem swapInt (n m : Nat) (f : Nat → Nat → Int) :
    isum n (fun i => isum m (f i)) = isum m (fun j => isum n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [isum]
    induction m with
    | zero => rfl
    | succ m ih => rw [isum,Int.add_zero]; exact ih
  | succ n ih =>
    simp only [isum]
    rw [ih,isumAdd]

theorem pure_test (f : Int → Int) (d k : Int)
    (h : total9*k ≤ zero9*f 0+average 9 weight9 f (X9 d)) :
    k ≤ f 0 ∨ ∃ i : Fin 9, k ≤ f (X9 d i.val) := by
  by_cases endpt : k ≤ f 0
  · exact Or.inl endpt
  right
  apply Classical.byContradiction
  intro no
  have bound : average 9 weight9 f (X9 d) ≤ k*isum 9 weight9 := by
    unfold average
    rw [← isumMul]
    apply isumMono
    intro i hi
    have t : ¬k ≤ f (X9 d i) := fun g => no ⟨⟨i,hi⟩,g⟩
    rw [Int.mul_comm k]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (exact9.2.2.1 ⟨i,hi⟩)
  have t := Int.mul_lt_mul_of_pos_left (show f 0<k by omega) (show 0<zero9 by decide)
  unfold total9 at h
  rw [Int.add_mul,Int.mul_comm (isum 9 weight9)] at h
  omega

def mixture (s : Nat) (w a b : Nat → Int) (d x : Int) :=
  isum s (fun i => w i * loss (d*2304) (a i) (b i) x)

theorem rational_game_lower (s : Nat) (w a b : Nat → Int) (d : Int)
    (hd : 0<d) (pos : ∀ i, i<s → 0≤w i)
    (knots : ∀ i, i<s → 0≤a i ∧ a i≤b i ∧ b i≤d*2304) :
    ∃ x : Int, 0≤x ∧ x≤d*2304 ∧
      4025*((d*2304)*(d*2304))*isum s w ≤ 107136*mixture s w a b d x := by
  let N := d*2304
  let target := 4025*(N*N)
  let f := fun x => 107136*mixture s w a b d x
  have each : ∀ i, i<s →
       target*total9 ≤ 107136*(zero9*(a i*a i)+average 9 weight9 (loss N (a i) (b i)) (X9 d)) :=
    fun i hi => rational_lower d _ _ hd (knots i hi).1 (knots i hi).2.1 (knots i hi).2.2
  have h := mix_bound s w _ _ pos each
  have out : total9*(target*isum s w) ≤ zero9*f 0+average 9 weight9 f (X9 d) := by
    rw [← Int.mul_assoc,Int.mul_comm total9 target]
    apply Int.le_trans h
    simp only [Int.mul_add,isumAdd]
    apply Int.add_le_add
    · simp only [f,mixture]
      rw [← isumMul,← isumMul]
      apply isumMono
      intro i hi
      dsimp only
      unfold loss
      rw [if_pos (knots i hi).1,Int.zero_mul,Int.sub_zero]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      exact Int.le_refl _
    · simp only [average,f,mixture]
      conv =>
        lhs
        arg 2
        ext i
        rw [← isumMul, ← isumMul]
      rw [swapInt]
      apply isumMono
      intro j _
      dsimp only
      rw [← isumMul,← isumMul]
      apply isumMono
      intro i _
      dsimp only
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      exact Int.le_refl _
  rcases pure_test f d (target*isum s w) out with h0 | ⟨j,hj⟩
  · exact ⟨0,by omega,by omega,h0⟩
  · have bounds : ∀ i : Fin 9, 0≤coord9 i.val ∧ coord9 i.val≤2304 := by decide
    have nn : 0≤d := by omega
    exact ⟨X9 d j.val,Int.mul_nonneg nn (bounds j).1,
      Int.mul_le_mul_of_nonneg_left (bounds j).2 nn,hj⟩

#print axioms swapInt
#print axioms pure_test
#print axioms rational_game_lower

end FiniteLabels
