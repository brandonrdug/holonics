import HolonicsResearch.HNN.CrossingCurrent

/-!
# What an exchange can erase

Observe a predicate before a cut and another after it, at n places.
Both, first alone, second alone and neither are the four cells. The
earlier and later populations stay fixed while two places exchange
their later observations. At this resolution every effective trade
is a unit circulation on a rectangle. Its cost in current is n.

The exact number of arbitrary exchanges a positive current can
survive is the observed joint count minus the quotient of the two
marginals' product by n, minus one. The remainder of that division
controls how much positive current survives the first exchange.
-/

namespace Holonics.Exchange

structure Cells where
  both : ℕ
  earlier : ℕ
  later : ℕ
  neither : ℕ

namespace Cells

def total (s : Cells) := s.both + s.earlier + s.later + s.neither
def left (s : Cells) := s.both + s.earlier
def right (s : Cells) := s.both + s.later
def current (s : Cells) := (s.both : ℤ)*s.total - (s.left : ℤ)*s.right
def above (s : Cells) := s.left*s.right < s.both*s.total
def floor (s : Cells) := s.left*s.right/s.total
def radius (s : Cells) := s.both - (s.floor+1)
def survives (s : Cells) := (s.both-1)*s.total - s.left*s.right

def table (s : Cells) : Bool → Bool → ℤ
  | true, true => s.both
  | true, false => s.earlier
  | false, true => s.later
  | false, false => s.neither

theorem rectangle (s : Cells) :
    s.current = CrossingCurrent.minor s.both s.earlier s.later s.neither := by
  simp only [current, total, left, right, CrossingCurrent.minor, Nat.cast_add]
  ring

theorem same (s : Cells) :
    CrossingCurrent.current s.table true true = s.current := by
  simp [CrossingCurrent.current, CrossingCurrent.mass, CrossingCurrent.row,
    CrossingCurrent.col, table, current, total, left, right]
  ring

theorem positive (s : Cells) : s.above ↔ 0 < s.current := by
  rw [current, sub_pos, above]
  exact_mod_cast Iff.rfl

theorem inhabited (s : Cells) (h : s.above) : 0 < s.total := by
  by_contra! h₀
  have : s.total = 0 := by omega
  simp [above, this] at h

theorem quotient (s : Cells) (h : 0 < s.total) :
    s.above ↔ s.floor < s.both := (Nat.div_lt_iff_lt_mul h).symm

inductive Trade : Cells → Cells → Prop
  | separate (a b c d : ℕ) : Trade ⟨a+1,b,c,d+1⟩ ⟨a,b+1,c+1,d⟩
  | join (a b c d : ℕ) : Trade ⟨a,b+1,c+1,d⟩ ⟨a+1,b,c,d+1⟩
  | same (s : Cells) : Trade s s

inductive Walk : ℕ → Cells → Cells → Prop
  | stay (s : Cells) : Walk 0 s s
  | step {k : ℕ} {s t u : Cells} (p : Walk k s t) (q : Trade t u) : Walk (k+1) s u

variable {s t u : Cells} {k : ℕ}

theorem trade (h : Trade s t) : s.left = t.left ∧ s.right = t.right ∧
    s.total = t.total ∧ s.both ≤ t.both+1 ∧ t.both ≤ s.both+1 := by
  cases h <;> simp [left, right, total] <;> omega

theorem conserved (p : Walk k s t) : s.left = t.left ∧ s.right = t.right ∧
    s.total = t.total ∧ s.both ≤ t.both+k ∧ t.both ≤ s.both+k := by
  induction p with
  | stay => simp
  | step _ h ih =>
    have := trade h
    omega

theorem residue (p : Walk k s t) :
    s.current % (s.total : ℤ) = t.current % (s.total : ℤ) := by
  obtain ⟨l,r,n,-⟩ := conserved p
  rw [current, current, ← l, ← r, ← n, sub_eq_add_neg, sub_eq_add_neg]
  simp [Int.add_emod]

/-- Actually realize k disjoint adverse exchanges from the two diagonal cells. -/
theorem disjoint (k a b c d : ℕ) :
    Walk k ⟨a+k,b,c,d+k⟩ ⟨a,b+k,c+k,d⟩ := by
  induction k generalizing a d with
  | zero => exact Walk.stay _
  | succ k ih =>
    have e := Walk.step (ih (a+1) (d+1)) (Trade.separate a (b+k) (c+k) d)
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using e

theorem enough (s : Cells) (h : s.above) :
    s.radius+1 ≤ s.both ∧ s.radius+1 ≤ s.neither := by
  have hn := inhabited s h
  have hx := (quotient s hn).mp h
  have le : (s.both-s.neither)*s.total ≤ s.left*s.right := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    have hd := Nat.mul_le_mul_left s.neither (show s.both ≤ s.total by unfold total; omega)
    calc
      _ ≤ s.both*s.total + s.earlier*s.later := Nat.le_add_right _ _
      _ = s.left*s.right + s.neither*s.both := by unfold total left right; ring
      _ ≤ _ := Nat.add_le_add_left hd _
  have hy : s.both-s.neither ≤ s.floor := (Nat.le_div_iff_mul_le hn).mpr le
  unfold radius
  omega

theorem retains (h : s.above) (p : Walk k s t) (hk : k ≤ s.radius) : t.above := by
  obtain ⟨l,r,n,b,-⟩ := conserved p
  have hn := inhabited s h
  have hx := (quotient s hn).mp h
  have he : t.floor = s.floor := by rw [floor, floor, l,r,n]
  rw [quotient t (n ▸ hn), he]
  unfold radius at hk
  omega

theorem sharp (s : Cells) (h : s.above) :
    ∃ t, Walk (s.radius+1) s t ∧ ¬ t.above := by
  obtain ⟨ha,hd⟩ := enough s h
  let t : Cells := ⟨s.both-(s.radius+1),s.earlier+(s.radius+1),
    s.later+(s.radius+1),s.neither-(s.radius+1)⟩
  have p : Walk (s.radius+1) s t := by
    have e := disjoint (s.radius+1) (s.both-(s.radius+1)) s.earlier s.later (s.neither-(s.radius+1))
    rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hd] at e
  refine ⟨t,p,?_⟩
  obtain ⟨l,r,n,-⟩ := conserved p
  have hf : t.floor = s.floor := by rw [floor, floor, l,r,n]
  have hn := inhabited s h
  rw [quotient t (n ▸ hn),hf]
  change ¬s.floor < s.both - (s.radius+1)
  unfold radius
  omega

theorem exact_radius (s : Cells) (h : s.above) (k : ℕ) :
    k ≤ s.radius ↔ ∀ m ≤ k, ∀ t, Walk m s t → t.above := by
  constructor
  · intro hk m hm t p
    exact retains h p (hm.trans hk)
  · intro all
    obtain ⟨t,p,neg⟩ := sharp s h
    by_contra! hc
    exact neg (all _ hc t p)

/-- One exchange may leave only a single unit of current.
Rounding the independent joint count first would miss the residue. -/
theorem dosage (s : Cells) (h : s.above) (hp : 0 < s.radius) :
    s.total*s.radius = s.survives + (s.left*s.right)%s.total := by
  have e := Nat.div_add_mod (s.left*s.right) s.total
  have f : s.total*s.floor + (s.left*s.right)%s.total = s.left*s.right := e
  have d := (quotient s (inhabited s h)).mp h
  have large : s.left*s.right < (s.both-1)*s.total := by
    apply (Nat.div_lt_iff_lt_mul (inhabited s h)).mp
    change s.floor < _
    unfold radius at hp
    omega
  rw [Nat.sub_mul,one_mul,mul_comm s.both] at large
  unfold survives radius
  rw [Nat.mul_sub, Nat.mul_add, mul_one, Nat.sub_mul, one_mul,mul_comm s.both]
  omega

theorem survives_iff (s : Cells) :
    0 < s.survives ↔ 0 < s.radius := by
  by_cases hn : s.total = 0
  · have he : s.both = 0 := by unfold total at hn; omega
    simp [survives, radius, he]
  have e : s.floor < s.both-1 ↔ s.left*s.right < (s.both-1)*s.total :=
    Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)
  unfold survives
  unfold radius
  omega

/-- Floor a difference of two nonnegative ratios. Taking floors
separately is off by one exactly when the earlier fraction is smaller
and the difference of quotients is positive. -/
theorem borrow (a b x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (a*y - b*x) / (x*y) =
      a/x - b/y - (if (a%x)*y < (b%y)*x then 1 else 0) := by
  have e : a*y = a/x*(x*y) + (a%x)*y := by
    rw [show a/x*(x*y) = x*(a/x)*y by ring, ← add_mul, Nat.div_add_mod]
  have f : b*x = b/y*(x*y) + (b%y)*x := by
    rw [show b/y*(x*y) = y*(b/y)*x by ring, ← add_mul, Nat.div_add_mod]
  have u := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt a hx) hy
  have v : (b%y)*x < x*y := by
    rw [mul_comm x]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt b hy) hx
  rw [e,f]
  by_cases h : a/x ≤ b/y
  · have := Nat.mul_le_mul_right (x*y) h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_sub]
    exact Nat.div_eq_of_lt (by omega)
  have g := Nat.mul_le_mul_right (x*y) (show b/y+1 ≤ a/x by omega)
  rw [add_mul,one_mul] at g
  split
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.sub_mul,one_mul]
      omega
    · rw [add_mul,one_mul,Nat.sub_mul,Nat.sub_mul,one_mul]
      omega
  · rw [Nat.sub_zero]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul]
      omega
    · rw [add_mul,one_mul,Nat.sub_mul]
      omega

def budget (s : Cells) (h : ℕ) := h*s.survives/(s.left*s.total)

theorem project (s : Cells) (h : ℕ) (hl : 0 < s.left) :
    let a := h*(s.both-1)
    let b := h*s.right
    s.budget h = a/s.left - b/s.total -
      (if a%s.left*s.total < b%s.total*s.left then 1 else 0) := by
  have hn : 0 < s.total := by unfold left at hl; unfold total; omega
  dsimp
  rw [← borrow _ _ _ _ hl hn, budget, survives, Nat.mul_sub, ← mul_assoc,
    show h * (s.left*s.right) = h*s.right*s.left by ring]

theorem bounded (s : Cells) (h : ℕ) : s.budget h ≤ h := by
  by_cases hl : 0 < s.left
  · rw [project s h hl]
    apply le_trans (Nat.sub_le _ _)
    apply le_trans (Nat.sub_le _ _)
    have he : s.both-1 ≤ s.left := by unfold left; omega
    exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left h he))
      (by rw [Nat.mul_div_cancel _ hl])
  · simp [budget,Nat.eq_zero_of_not_pos hl]

/-! ## A decision criterion

Look only at observations where the earlier event occurred. Predict
the later event at its marginal rate plus a nonnegative increment.
Express the increment x in units of 1/(left * total). The guarantee
is for the empirical conditional score under one possible exchange.
It does not assert that the same rate holds in a new history.
-/

def loss (s : Cells) (x : ℤ) : ℤ :=
  let p := (s.left : ℤ)*s.right + x
  s.both * ((s.left : ℤ)*s.total-p)^2 + s.earlier*p^2

def gain (s : Cells) (x : ℤ) : ℤ := 2*s.current*x - x^2

theorem score (s : Cells) (x : ℤ) :
    s.loss 0 - s.loss x = s.left*s.gain x := by
  simp only [loss, gain, current, left, Nat.cast_add]
  ring

theorem remaining (p : Walk 1 s t) (h : s.survives ≠ 0) :
    (s.survives : ℤ) ≤ t.current := by
  have le : s.left*s.right ≤ (s.both-1)*s.total := by
    unfold survives at h
    omega
  obtain ⟨l,r,n,c,_⟩ := conserved p
  rw [current, ← l, ← r, ← n, survives, Nat.cast_sub le]
  apply sub_le_sub _ (by simp)
  exact_mod_cast Nat.mul_le_mul_right s.total (show s.both-1 ≤ t.both by omega)

theorem guaranteed (p : Walk 1 s t) :
    (s.survives : ℤ)^2 ≤ t.gain s.survives := by
  by_cases h : s.survives = 0
  · simp [gain,h]
  have limit := remaining p h
  calc
    _ = 2*(s.survives : ℤ)*s.survives - (s.survives : ℤ)^2 := by ring
    _ ≤ _ := sub_le_sub (Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left limit (by decide)) (Int.natCast_nonneg _)) le_rfl

theorem adverse (s : Cells) :
    ∃ t, Walk 1 s t ∧ t.current ≤ (s.survives : ℤ) := by
  by_cases h : s.above
  · obtain ⟨a,d⟩ := enough s h
    let t : Cells := ⟨s.both-1,s.earlier+1,s.later+1,s.neither-1⟩
    have p : Walk 1 s t := by
      have e := disjoint 1 (s.both-1) s.earlier s.later (s.neither-1)
      rwa [Nat.sub_add_cancel (show 1 ≤ s.both by omega),
           Nat.sub_add_cancel (show 1 ≤ s.neither by omega)] at e
    obtain ⟨l,r,n,_⟩ := conserved p
    refine ⟨t,p,?_⟩
    rw [current, ← l, ← r, ← n, survives]
    change ((↑(s.both-1 : ℕ)) : ℤ)*s.total - (s.left : ℤ)*s.right ≤ _
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    omega
  · refine ⟨s, Walk.step (.stay _) (.same _), ?_⟩
    rw [positive] at h
    omega

/-- Every nonnegative proposal can face an exchange under which it
loses at least the square of its distance from the guaranteed optimum.
Together with guaranteed this gives the exact maximin increment. -/
theorem optimal (s : Cells) (x : ℤ) (hx : 0 ≤ x) :
    ∃ t, Walk 1 s t ∧
      t.gain x + (x - (s.survives : ℤ))^2 ≤ (s.survives : ℤ)^2 := by
  obtain ⟨t,p,low⟩ := adverse s
  refine ⟨t,p,?_⟩
  calc
    _ ≤ 2*(s.survives : ℤ)*x-x^2+(x - (s.survives : ℤ))^2 :=
      add_le_add (sub_le_sub (Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left low (by decide)) hx) le_rfl) le_rfl
    _ = _ := by ring

/-! ## Capacity and demand

Suppose that a second measurement gives this direction at most
u/v of an occurrence. In the application this is the squared diagonal
of a Gram matrix divided by the squared length of the row. On a circle
of H places take the largest allocation obeying both bounds. This
maximizes the conditional score among conservative allocations for
every permitted exchange, before any further spelling decisions.
-/

def issue (s : Cells) (H u v : ℕ) := min (s.budget H) (H*u/v)

theorem fits (s : Cells) (H u v k : ℕ) (hl : 0 < s.left) (hv : 0 < v) :
    k ≤ s.issue H u v ↔
    k * (s.left*s.total) ≤ H*s.survives ∧ k*v ≤ H*u := by
  have ht : 0 < s.total := by unfold left at hl; unfold total; omega
  rw [issue,budget,le_min_iff,Nat.le_div_iff_mul_le (Nat.mul_pos hl ht),
    Nat.le_div_iff_mul_le hv]

def scaledGain (s : Cells) (H k : ℕ) : ℤ :=
  let z : ℤ := (k * (s.left*s.total) : ℕ)
  2*(H*s.current)*z - z^2

/-- The ceiling and the certified demand are two upper bounds.
Multiplying the fractions can leave an admissible gain unclaimed. -/
theorem best (p : Walk 1 s t) (H u v k : ℕ) (hl : 0 < s.left) (hv : 0 < v)
    (hd : k * (s.left*s.total) ≤ H*s.survives) (hc : k*v ≤ H*u) :
    t.scaledGain H k ≤ t.scaledGain H (s.issue H u v) := by
  have h := (fits s H u v k hl hv).mpr ⟨hd,hc⟩
  by_cases h₀ : s.survives = 0
  · have hz : s.issue H u v = 0 := by simp [issue,budget,h₀]
    have : k = 0 := by omega
    rw [this,hz]
  obtain ⟨l,_,n,_⟩ := conserved p
  let a : ℤ := (k * (s.left*s.total) : ℕ)
  let b : ℤ := (s.issue H u v * (s.left*s.total) : ℕ)
  have hab : a ≤ b := Int.ofNat_le.mpr (Nat.mul_le_mul_right _ h)
  have lim := ((fits s H u v (s.issue H u v) hl hv).mp le_rfl).1
  have hb : b ≤ H*t.current := by
    apply le_trans _ (Int.mul_le_mul_of_nonneg_left (remaining p h₀) (Int.natCast_nonneg H))
    rw [← Nat.cast_mul]
    exact Int.ofNat_le.mpr lim
  have delta := Int.mul_nonneg (show 0 ≤ b-a by omega)
    (show 0 ≤ 2*(H*t.current)-a-b by omega)
  unfold scaledGain
  rw [← l, ← n]
  change 2*(H*t.current)*a-a^2 ≤ 2*(H*t.current)*b-b^2
  calc
    _ ≤ 2*(H*t.current)*a-a^2 + (b-a)*(2*(H*t.current)-a-b) := le_add_of_nonneg_right delta
    _ = _ := by ring

/-! ## Restricted exchanges

Equal length, common route and common phase can each constrain which
places may trade. For a disjoint collection of such groups, the total
possible decrease of the joint count is exactly the sum of the smaller
diagonal counts inside the groups. It can be zero even when the pooled
table has a large positive current.
-/

def limit (s : Cells) := min s.both s.neither

theorem cannot_cross (p : Walk k s t) : s.both ≤ t.both + s.limit := by
  obtain ⟨l,r,n,_⟩ := conserved p
  unfold limit
  unfold left at l
  unfold right at r
  unfold total at n
  omega

def least (s : Cells) : Cells :=
  ⟨s.both-s.limit,s.earlier+s.limit,s.later+s.limit,s.neither-s.limit⟩

theorem attain (s : Cells) : Walk s.limit s s.least := by
  have ha : s.limit ≤ s.both := min_le_left _ _
  have hd : s.limit ≤ s.neither := min_le_right _ _
  have p := disjoint s.limit (s.both-s.limit) s.earlier s.later (s.neither-s.limit)
  rwa [Nat.sub_add_cancel ha,Nat.sub_add_cancel hd] at p

section Groups
open Finset
variable {I : Type*} [Fintype I]

def pool (x : I → Cells) : Cells :=
  ⟨∑ i, (x i).both, ∑ i, (x i).earlier, ∑ i, (x i).later, ∑ i, (x i).neither⟩

theorem pooled {x y : I → Cells} {w : I → ℕ} (p : ∀ i, Walk (w i) (x i) (y i)) :
    (pool x).left = (pool y).left ∧ (pool x).right = (pool y).right ∧
    (pool x).total = (pool y).total ∧
    (pool x).both ≤ (pool y).both + ∑ i, (x i).limit := by
  simp only [pool, left, right, total, ← sum_add_distrib]
  exact ⟨sum_congr rfl (fun i _ => (conserved (p i)).1),
    sum_congr rfl (fun i _ => (conserved (p i)).2.1),
    sum_congr rfl (fun i _ => (conserved (p i)).2.2.1),
    sum_le_sum (fun i _ => cannot_cross (p i))⟩

theorem obstruction (x : I → Cells) :
    (∀ (y : I → Cells) (w : I → ℕ), (∀ i, Walk (w i) (x i) (y i)) → (pool y).above) ↔
    (pool x).left*(pool x).right <
      ((pool x).both - ∑ i, (x i).limit) * (pool x).total := by
  constructor
  · intro h
    let y := fun i => (x i).least
    have p : ∀ i, Walk (x i).limit (x i) (y i) := fun i => attain _
    obtain ⟨l,r,n,_⟩ := pooled p
    have e : (pool x).both = (pool y).both + ∑ i, (x i).limit := by
      simp only [pool, y, least, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => (Nat.sub_add_cancel (min_le_left _ _)).symm)
    rw [l,r,n,e,Nat.add_sub_cancel]
    exact h y _ p
  · intro h y w p
    obtain ⟨l,r,n,c⟩ := pooled p
    rw [above, ← l, ← r, ← n]
    exact h.trans_le (Nat.mul_le_mul_right _ (by omega))

end Groups

end Cells

#print axioms Cells.same
#print axioms Cells.residue
#print axioms Cells.exact_radius
#print axioms Cells.dosage
#print axioms Cells.survives_iff
#print axioms Cells.project
#print axioms Cells.bounded
#print axioms Cells.score
#print axioms Cells.guaranteed
#print axioms Cells.optimal
#print axioms Cells.fits
#print axioms Cells.best
#print axioms Cells.obstruction

end Holonics.Exchange
