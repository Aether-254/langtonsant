import A219Parity

/-!
# Front A: first-return renewal for every width and every word length

Only the published A219Parity is required. This file spells out the
uniform word-to-block transport and push enumeration documented for A296.
It does not import a missing scratch module, assume a census, or assert
anything about the dynamics. The precise bridge to the four A219 equations
is `hit` itself. Width k means k columns, i.e. 2*k bits.

One balanced column-walk prefix resets both increments. Partition on the
*first* such prefix. The correction for enabling gate k+1 at length L is
the first-return mass at k+1 times the free suffix mass; for bridges the
suffix instead contributes the unrestricted return count. This gives a
triangular recurrence even with a moving gate cutoff.
-/

namespace LangtonsAnt.A321

open A219

/-- Split a word into even and odd positions, keeping a last unpaired bit. -/
def rows : List Bool → Row
  | [] => ⟨[], []⟩
  | [a] => ⟨[a], []⟩
  | a :: b :: xs => ⟨a :: (rows xs).ev, b :: (rows xs).od⟩

def pref (k : Nat) (w : List Bool) : Row :=
  ⟨(rows w).ev.take k, (rows w).od.take k⟩

/-- The original uniform four-equation match, not a surrogate count. -/
def hit (k : Nat) (w : List Bool) : Bool :=
  decide (MatchAt k (pref k w) (pref k w) (pref k w) (pref k w))

/-- All gates 1,...,m are avoided. -/
def safe : Nat → List Bool → Bool
  | 0, _ => true
  | m + 1, w => safe m w && !(hit (m+1) w)

/-- Strictly below n: gate 0 is never tested. -/
def cutFree (n : Nat) (w : List Bool) : Bool :=
  (List.range n).all (fun k => if 1 ≤ k then !(hit k w) else true)

theorem cutFree_succ (m : Nat) (w : List Bool) : cutFree (m+1) w = safe m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold cutFree at *
    rw [List.range_succ, List.all_append, ih]
    simp [safe]

theorem cutFree_eq (n : Nat) (w : List Bool) : cutFree n w = safe (n-1) w := by
  cases n with
  | zero => rfl
  | succ m => exact cutFree_succ m w

theorem row_lengths (w : List Bool) :
    (rows w).ev.length = (w.length + 1) / 2 ∧ (rows w).od.length = w.length / 2 := by
  match w with
  | [] => decide
  | [_] => simp [rows]
  | _ :: _ :: xs =>
    have ih := row_lengths xs
    simp only [rows, List.length_cons]
    constructor <;> omega

theorem rows_append (k : Nat) (x y : List Bool) (hx : x.length = 2*k) :
    (rows (x ++ y)).ev = (rows x).ev ++ (rows y).ev ∧
    (rows (x ++ y)).od = (rows x).od ++ (rows y).od := by
  induction k generalizing x with
  | zero => have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [this, rows]
  | succ k ih =>
    match x with
    | [] => simp at hx
    | [_] => simp at hx; omega
    | a :: b :: xs =>
      simp only [List.length_cons] at hx
      obtain ⟨e, o⟩ := ih xs (by omega)
      simp [rows, e, o]

theorem hit_append (k j : Nat) (x y : List Bool) (hx : x.length = 2*j) (hk : k ≤ j) :
    hit k (x ++ y) = hit k x := by
  have h := row_lengths x
  obtain ⟨e, o⟩ := rows_append j x y hx
  have hp : pref k (x ++ y) = pref k x := by
    unfold pref
    rw [e, o, List.take_append_of_le_length (by omega : k ≤ (rows x).ev.length),
              List.take_append_of_le_length (by omega : k ≤ (rows x).od.length)]
  rw [hit, hp]
  rfl

theorem safe_append (k j : Nat) (x y : List Bool) (hx : x.length = 2*j) (hk : k ≤ j) :
    safe k (x ++ y) = safe k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [safe, safe, hit_append (k+1) j x y hx hk, ih (by omega)]

theorem hit_short (k : Nat) (x : List Bool) (h : x.length < 2*k) : hit k x = false := by
  have hlen := row_lengths x
  unfold hit
  apply decide_eq_false
  intro hc
  have hodd := hc.1.2
  simp only [pref, List.length_take] at hodd
  omega

/-- Signed offset of one parity walk. -/
def height (xs : List Bool) : Int := 2 * (cnt xs : Int) - xs.length

def atPair (a b : Int) (x : List Bool) : Bool :=
  decide (height (rows x).ev = a ∧ height (rows x).od = b)

theorem hit_exact (k : Nat) (x : List Bool) (h : x.length = 2*k) :
    hit k x = atPair 0 0 x := by
  have hlen := row_lengths x
  have hp : pref k x = rows x := by
    unfold pref
    rw [List.take_of_length_le (by omega : (rows x).ev.length ≤ k),
        List.take_of_length_le (by omega : (rows x).od.length ≤ k)]
  unfold hit atPair
  rw [hp, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  unfold MatchAt Width Row.ones Row.sgn height
  constructor
  · intro hr; constructor <;> omega
  · intro hr; repeat' first | constructor | omega

theorem atPair_reset (k : Nat) (x y : List Bool) (hx : x.length = 2*k)
    (h : atPair 0 0 x = true) : atPair 0 0 (x ++ y) = atPair 0 0 y := by
  obtain ⟨e, o⟩ := rows_append k x y hx
  unfold atPair height at *
  rw [decide_eq_true_iff] at h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, e, o,
    cnt_append, cnt_append, List.length_append, List.length_append]
  constructor <;> intro hr <;> constructor <;> omega

def delta (a : Bool) : Int := if a then 1 else -1

theorem atPair_cons (a b : Int) (c d : Bool) (xs : List Bool) :
    atPair a b (c :: d :: xs) = atPair (a - delta c) (b - delta d) xs := by
  unfold atPair height
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [rows, cnt, List.length_cons]
  cases c <;> cases d <;> simp [delta] <;> constructor <;> intro hr <;> constructor <;> omega

/-- Sum a natural weight over all length-L Boolean words. -/
def mass : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f => mass n (fun w => f (false :: w)) + mass n (fun w => f (true :: w))

theorem mass_congr (L : Nat) {f g : List Bool → Nat}
    (h : ∀ w, w.length = L → f w = g w) : mass L f = mass L g := by
  induction L generalizing f g with
  | zero => exact h [] rfl
  | succ L ih =>
    rw [mass, mass]
    congr 1
    · apply ih; intro w hw; exact h (false :: w) (by simp [hw])
    · apply ih; intro w hw; exact h (true :: w) (by simp [hw])

theorem mass_const (L c : Nat) : mass L (fun _ => c) = 2^L * c := by
  induction L with
  | zero => simp [mass]
  | succ L ih =>
    rw [mass, ih, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem mass_add (L : Nat) (f g : List Bool → Nat) :
    mass L (fun x => f x + g x) = mass L f + mass L g := by
  induction L generalizing f g with
  | zero => rfl
  | succ L ih =>
    simp only [mass]
    rw [ih (fun w => f (false :: w)) (fun w => g (false :: w)),
        ih (fun w => f (true :: w)) (fun w => g (true :: w))]
    omega

theorem mass_mul (L : Nat) (f : List Bool → Nat) (a : Nat) :
    mass L (fun x => f x * a) = mass L f * a := by
  induction L generalizing f with
  | zero => rfl
  | succ L ih =>
    simp only [mass, Nat.add_mul]
    rw [ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]

theorem mass_split (m n : Nat) (f : List Bool → Nat) :
    mass (m+n) f = mass m (fun x => mass n (fun y => f (x++y))) := by
  induction m generalizing f with
  | zero => simp [mass]
  | succ m ih =>
    simp only [Nat.succ_add, mass, ih, List.cons_append]

theorem mass_product (m n : Nat) (f g p : List Bool → Nat)
    (h : ∀ x y, x.length = m → y.length = n → p (x ++ y) = f x * g y) :
    mass (m+n) p = mass m f * mass n g := by
  rw [mass_split, ← mass_mul]
  apply mass_congr
  intro x hx
  rw [Nat.mul_comm, ← mass_mul]
  exact mass_congr _ (fun y hy => (h x y hx hy).trans (Nat.mul_comm _ _))

def bit (b : Bool) : Nat := if b then 1 else 0

/-- A296-style enumeration by pushing the final bit. -/
def words : (L : Nat) → List (Vector Bool L)
  | 0 => [#v[]]
  | L+1 => (words L).map (·.push false) ++ (words L).map (·.push true)

theorem words_mass (L : Nat) (p : List Bool → Bool) :
    ((words L).filter fun w => p w.toList).length = mass L (fun w => bit (p w)) := by
  induction L generalizing p with
  | zero => simp [words, mass, bit]; split <;> simp_all
  | succ L ih =>
    rw [words, List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map, mass_split L 1]
    simp only [Function.comp_def, Vector.toList_push, mass]
    rw [ih (fun w => p (w ++ [false])), ih (fun w => p (w ++ [true]))]
    exact (mass_add L (fun w => bit (p (w ++ [false]))) (fun w => bit (p (w ++ [true])))).symm

/-- The number of length-k ±1 walks from zero to a, by the Pascal recurrence. -/
def walk : Nat → Int → Nat
  | 0, a => if a = 0 then 1 else 0
  | k+1, a => walk k (a - delta false) + walk k (a - delta true)

/-- The two parity coordinates are independent before any gate is imposed. -/
theorem walk_product (k : Nat) (a b : Int) :
    mass (2*k) (fun x => bit (atPair a b x)) = walk k a * walk k b := by
  induction k generalizing a b with
  | zero =>
    simp [mass, rows, atPair, height, cnt, walk, bit]
    split <;> split <;> simp_all <;> omega
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k+1+1 by omega]
    simp only [mass, atPair_cons, ih, walk, Nat.add_mul, Nat.mul_add]
    ac_rfl

/-- Survivors of gates 1,...,m subject to an additional terminal test. -/
def census (m L : Nat) (p : List Bool → Bool) : Nat :=
  mass L (fun x => bit (safe m x && p x))

def free (m L : Nat) : Nat := census m L (fun _ => true)

def bridges (m j : Nat) : Nat := census m (2*j) (atPair 0 0)

/-- The number of paths avoiding all earlier gates and returning at gate m+1. -/
def first (m : Nat) : Nat := bridges m (m+1)

/-- Split off the first-hit cylinder at width m+1. The terminal test p need
only factor through the suffix q when the prefix is balanced. -/
theorem renewal (m t : Nat) (p q : List Bool → Bool)
    (h : ∀ x y, x.length = 2*(m+1) → y.length = t →
      atPair 0 0 x = true → p (x ++ y) = q y) :
    census m (2*(m+1)+t) p =
      census (m+1) (2*(m+1)+t) p + first m * mass t (fun y => bit (q y)) := by
  let lost := fun w => bit (safe m w && hit (m+1) w && p w)
  have hl : mass (2*(m+1)+t) lost = first m * mass t (fun y => bit (q y)) := by
    unfold first bridges census
    apply mass_product
    intro x y hx hy
    unfold lost
    rw [safe_append m (m+1) x y hx (by omega),
        hit_append (m+1) (m+1) x y hx (by omega), hit_exact _ _ hx]
    cases h0 : atPair 0 0 x with
    | false => simp [bit]
    | true =>
      rw [h x y hx hy h0]
      cases safe m x <;> simp [bit]
  rw [← hl]
  unfold census
  rw [← mass_add]
  apply mass_congr
  intro w _
  unfold lost
  rw [safe]
  cases safe m w <;> cases hit (m+1) w <;> simp [bit]

theorem bridges_renewal (m j : Nat) (h : m+1 ≤ j) :
    bridges m j = bridges (m+1) j + first m * (walk (j-(m+1)) 0 * walk (j-(m+1)) 0) := by
  have h0 := renewal m (2*(j-(m+1))) (atPair 0 0) (atPair 0 0)
    (fun x y hx _ hq => atPair_reset (m+1) x y hx hq)
  rw [show 2*(m+1) + 2*(j-(m+1)) = 2*j by omega, walk_product] at h0
  exact h0

theorem free_renewal (m L : Nat) (h : 2*(m+1) ≤ L) :
    free m L = free (m+1) L + first m * 2^(L-2*(m+1)) := by
  have h0 := renewal m (L-2*(m+1)) (fun _ => true) (fun _ => true)
    (fun _ _ _ _ _ => rfl)
  rw [Nat.add_sub_of_le h, mass_const, show bit true = 1 by rfl, Nat.mul_one] at h0
  exact h0

theorem free_short (m L : Nat) (h : L < 2*(m+1)) :
    free (m+1) L = free m L := by
  unfold free census
  apply mass_congr
  intro x hx
  simp [safe, hit_short _ _ (by omega : x.length < 2*(m+1))]

/-- Triangular computation of bridges avoiding the first m gates (m ≤ j).
The coefficients come solely from unrestricted one-dimensional walk counts. -/
def bridgeCount : Nat → Nat → Nat
  | 0, j => walk j 0 * walk j 0
  | m+1, j => bridgeCount m j -
      bridgeCount m (m+1) * (walk (j-(m+1)) 0 * walk (j-(m+1)) 0)

def freeCount : Nat → Nat → Nat
  | 0, L => 2^L
  | m+1, L => if 2*(m+1) ≤ L then
      freeCount m L - bridgeCount m (m+1) * 2^(L-2*(m+1))
    else freeCount m L

theorem bridges_eq (m j : Nat) (h : m ≤ j) : bridges m j = bridgeCount m j := by
  induction m generalizing j with
  | zero =>
    unfold bridges census
    simp only [safe, Bool.true_and, bridgeCount, walk_product]
  | succ m ih =>
    have hr := bridges_renewal m j h
    unfold first at hr
    rw [ih j (by omega), ih (m+1) (by omega)] at hr
    rw [bridgeCount]
    omega

theorem first_eq (m : Nat) : first m = bridgeCount m (m+1) :=
  bridges_eq m (m+1) (by omega)

theorem free_eq (m L : Nat) : free m L = freeCount m L := by
  induction m with
  | zero =>
    unfold free census
    simp only [safe, Bool.true_and, freeCount, mass_const, show bit true = 1 by rfl, Nat.mul_one]
  | succ m ih =>
    rw [freeCount]
    split
    · rename_i h
      have hr := free_renewal m L h
      rw [ih, first_eq] at hr
      omega
    · rw [free_short m L (by omega), ih]

/-- List-level count for vectors of *any* length and cutoff, including n=0. -/
def cutFreeList (n L : Nat) : List (Vector Bool L) :=
  (words L).filter (fun w => cutFree n w.toList)

theorem cutFreeList_eq_free (n L : Nat) : (cutFreeList n L).length = free (n-1) L := by
  unfold cutFreeList free census
  rw [words_mass]
  simp only [cutFree_eq, Bool.and_true]

/-- The full family, without enumerating a single length-L word. -/
theorem cutFreeList_eq (n L : Nat) : (cutFreeList n L).length = freeCount (n-1) L := by
  rw [cutFreeList_eq_free, free_eq]

theorem first_eight : first 7 = 1876 := by
  rw [first_eq]
  decide +kernel

theorem cutFree10_L16 : (cutFreeList 10 16).length = 39340 := by
  rw [cutFreeList_eq]
  decide +kernel

#print axioms cutFree_succ
#print axioms cutFree_eq
#print axioms row_lengths
#print axioms rows_append
#print axioms hit_append
#print axioms safe_append
#print axioms hit_short
#print axioms hit_exact
#print axioms atPair_reset
#print axioms atPair_cons
#print axioms mass_congr
#print axioms mass_const
#print axioms mass_add
#print axioms mass_mul
#print axioms mass_split
#print axioms mass_product
#print axioms words_mass
#print axioms walk_product
#print axioms renewal
#print axioms bridges_renewal
#print axioms free_renewal
#print axioms free_short
#print axioms bridges_eq
#print axioms first_eq
#print axioms free_eq
#print axioms cutFreeList_eq_free
#print axioms cutFreeList_eq
#print axioms first_eight
#print axioms cutFree10_L16

end LangtonsAnt.A321
