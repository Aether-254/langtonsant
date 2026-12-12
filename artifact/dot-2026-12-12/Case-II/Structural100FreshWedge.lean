import PeriodicWordRealization
import Init.Data.Int.Gcd

/-!
# A fresh wedge for oblique (and axial) drift

For a positive vertical speed a and 0 ≤ b ≤ a, any consistent word drifting
(b,-a) needs level width at least 7*a - gcd(a,b), where the level of (x,y)
is a*x + b*y.  This uses the white starting background, not merely a
turning walk. More generally it holds for any finite-support ant run unbounded
to the south that stays inside a band of those levels.

The local barrier has five rows. At depth y=0,...,4 below its top row, the
permitted columns are 0 ≤ x < 6+y. Arbitrary time and board evolution north
of the wedge are allowed, including reentry at any column of the right parity.
The two lists are just finite inductive-invariant witnesses, not assumed
enumerations. A failed check, including exhaustion of its local fuel, is false.
The proof pattern is shared with the diagonal WhiteBarrier development, but
these are axis-aligned coordinates and this construction does not import it.
-/

namespace LangtonsAnt.FreshWedge

def dx : Direction → Int
  | .north | .south => 0
  | .east => 1
  | .west => -1

def down : Direction → Int
  | .north => -1
  | .south => 1
  | .east | .west => 0

def idx (x y : Int) : Nat := 16 * y.toNat + x.toNat

def check (good : Nat → Bool) :
    Nat → Nat → Int → Int → Direction → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, x, y, d =>
    if y < 0 then good m
    else if 5 ≤ y then false
    else if x < 0 ∨ 6 + y ≤ x then true
    else
      let j := idx x y
      let e := turn (m.testBit j) d
      check good fuel (m ^^^ 2^j) (x + dx e) (y + down e) e

def closed (xs : List Int) (masks : List Nat) : Bool :=
  masks.all fun m => xs.all fun x => check masks.contains 100 m x 0 .south

def Safe (good : Nat → Bool) (xs : List Int) : Prop :=
  good 0 = true ∧ ∀ m, good m = true → ∀ x ∈ xs,
    ∃ fuel, check good fuel m x 0 .south = true

theorem safe_of_closed {xs : List Int} {masks : List Nat}
    (h0 : masks.contains 0 = true) (hc : closed xs masks = true) :
    Safe masks.contains xs := by
  refine ⟨h0, ?_⟩
  intro m hm x hx
  simp only [closed, List.all_eq_true] at hc
  exact ⟨100, hc m (by simpa using hm) x hx⟩

def Inside (X Y : Int) (p : Point) : Prop :=
  Y - 5 < p.2 ∧ p.2 ≤ Y ∧ X ≤ p.1 ∧ p.1 < X + 6 + (Y - p.2)

def Agree (X Y : Int) (board : Board) (m : Nat) : Prop :=
  ∀ p, Inside X Y p →
    board p = m.testBit (idx (p.1-X) (Y-p.2))

theorem idx_inj {X Y : Int} {p q : Point}
    (hp : Inside X Y p) (hq : Inside X Y q)
    (he : idx (p.1-X) (Y-p.2) = idx (q.1-X) (Y-q.2)) :
    p = q := by
  simp only [Inside, idx] at hp hq he
  apply Prod.ext <;> omega

theorem agree_flip {X Y : Int} {board : Board} {m : Nat} {p : Point}
    (ha : Agree X Y board m) (hp : Inside X Y p) :
    Agree X Y (flip board p) (m ^^^ 2 ^ idx (p.1-X) (Y-p.2)) := by
  intro q hq
  have he : idx (p.1-X) (Y-p.2) = idx (q.1-X) (Y-q.2) ↔ q = p :=
    ⟨fun h => (idx_inj hp hq h).symm, fun h => by rw [h]⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ← ha q hq]
  by_cases h : q = p
  · subst q
    simp
  · simp [flip_other _ h, mt he.mp h]

theorem agree_above {X Y : Int} {board : Board} {m : Nat} {p : Point}
    (ha : Agree X Y board m) (hp : Y < p.2) :
    Agree X Y (flip board p) m := by
  intro q hq
  have hne : q ≠ p := by intro h; subst q; have := hq.2.1; omega
  rw [flip_other _ hne, ha q hq]

def Inv (X Y : Int) (good : Nat → Bool) (s : State) : Prop :=
  ∃ m fuel, Agree X Y s.board m ∧
    check good fuel m (s.pos.1-X) (Y-s.pos.2) s.dir = true

theorem inv_bound {X Y : Int} {good : Nat → Bool} {s : State}
    (hinv : Inv X Y good s) : Y - 5 < s.pos.2 := by
  obtain ⟨m, fuel, _, hc⟩ := hinv
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    apply Classical.byContradiction; intro h
    rw [check, ite_eq_right (by omega), ite_eq_left (by omega)] at hc
    contradiction

theorem move_x (p : Point) (d : Direction) :
    (move p d).1 = p.1 + dx d := by
  cases d <;> simp [move, dx] <;> omega

theorem move_y (p : Point) (d : Direction) :
    (move p d).2 = p.2 - down d := by
  cases d <;> simp [move, down] <;> omega

theorem check_above {good : Nat → Bool} {x y : Int}
    {d : Direction} {m f : Nat} (h : check good f m x y d = true)
    (hy : y < 0) : good m = true := by
  cases f with
  | zero => contradiction
  | succ f => rwa [check, ite_eq_left hy] at h

def Confinement (X Y : Int) (p : Point) : Prop :=
  Y - 5 < p.2 → p.2 ≤ Y → X ≤ p.1 ∧ p.1 < X + 6 + (Y - p.2)

theorem inv_step {X Y : Int} {good : Nat → Bool} {s : State}
    {xs : List Int} (hc : Safe good xs)
    (hinv : Inv X Y good s) (hstrip : Confinement X Y s.pos)
    (hentry : (step s).dir = .south → (step s).pos.2 = Y →
      (step s).pos.1 - X ∈ xs) :
    Inv X Y good (step s) := by
  have hy := inv_bound hinv
  obtain ⟨m, fuel, ha, hcheck⟩ := hinv
  by_cases hup : Y < s.pos.2
  · have hgood := check_above hcheck (by omega)
    have han : Agree X Y (step s).board m := agree_above ha hup
    by_cases hnew : Y < (step s).pos.2
    · refine ⟨m, 1, han, ?_⟩
      rw [check, ite_eq_left (by omega)]
      exact hgood
    · have hcross : (step s).dir = .south ∧ (step s).pos.2 = Y := by
        simp only [step, move_y] at hnew ⊢
        cases hd : turn (s.board s.pos) s.dir <;>
          rw [hd] at hnew <;> simp [down] at hnew ⊢ <;> omega
      obtain ⟨f,hf⟩ := hc.2 m hgood _ (hentry hcross.1 hcross.2)
      exact ⟨m, f, han, by rw [hcross.1, hcross.2, Int.sub_self]; exact hf⟩
  · have hw : Inside X Y s.pos := ⟨hy, by omega, hstrip hy (by omega)⟩
    have ⟨_, _, hxl, hxr⟩ := hw
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [check, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hcheck
      refine ⟨_, fuel, agree_flip ha hw, ?_⟩
      simp only [step, move_x, move_y, ha s.pos hw]
      rw [show ∀ a b c : Int, a + b - c = a - c + b from by intros; omega]
      rw [show ∀ a b c : Int, a - (b - c) = a - b + c from by intros; omega]
      exact hcheck

def Covers (X Y : Int) (s : State) (xs : List Int) : Prop :=
  ∀ x : Int, X ≤ x → x < X + 6 → (x+Y) % 2 = axisParity s → x-X ∈ xs

theorem confined_aux {X Y : Int} {s : State} {good : Nat → Bool}
    {xs : List Int} (hc : Safe good xs)
    (hcover : Covers X Y s xs) (hup : Y < s.pos.2)
    (hwhite : ∀ p, Inside X Y p → s.board p = false)
    (hstrip : ∀ t, Confinement X Y (run s t).pos) :
    ∀ t, Y - 5 < (run s t).pos.2 := by
  have h : ∀ t, Inv X Y good (run s t) := by
    intro t
    induction t with
    | zero =>
      rw [run_zero]
      refine ⟨0, 1, ?_, ?_⟩
      · intro p hp
        simp [hwhite p hp]
      · rw [check, ite_eq_left (by omega)]
        exact hc.1
    | succ t ih =>
      apply inv_step hc ih (hstrip t)
      intro hd hY
      have hh := hstrip (t+1)
      rw [run_succ] at hh
      obtain ⟨hl,hr⟩ := hh (by omega) (by omega)
      apply hcover _ hl (by omega)
      have he := axisParity_run s (t+1)
      rw [run_succ, axisParity, hd, weight, hY] at he
      simpa [Direction.horizontal] using he
  exact fun t => inv_bound (h t)

def masks0 : List Nat := [
  0x0, 0x6, 0x12, 0x18, 0x1e,
  0xc0006, 0xc0012, 0xc001e, 0x300012, 0x300018,
  0x30001e, 0x3c0012, 0x3c001e, 0x1800240012, 0xc0006002d0000,
  0xc0006002d0003, 0xc0006002d0006, 0xc0006002d0009, 0xc0006002d000c, 0xc0006002d000f,
  0xc0006002d0012, 0xc0006002d0018, 0xc0006002d001b, 0xc0006002d001e, 0xc001200090000,
  0xc001200090003, 0xc001200090006, 0xc001200090009, 0xc00120009000c, 0xc00120009000f,
  0xc001200090012, 0xc001200090018, 0xc00120009001b, 0xc00120009001e, 0xc001200390012,
  0xc001200390018, 0xc00120039001b, 0xc00120039001e, 0xc001e002d0000, 0xc001e002d0003,
  0xc001e002d0006, 0xc001e002d0009, 0xc001e002d000c, 0xc001e002d000f, 0xc001e002d0012,
  0xc001e002d0018, 0xc001e002d001b, 0xc001e002d001e]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert0 : closed [0, 2, 4] masks0 = true := by decide +kernel

def masks1 : List Nat := [
  0x0, 0x3, 0x9, 0xc, 0xf,
  0x21, 0x24, 0x27, 0x2d, 0x30,
  0x33, 0x39, 0x3c, 0x3f, 0x60003,
  0x60009, 0x6000f, 0x60021, 0x60027, 0x6002d,
  0x60033, 0x60039, 0x6003f, 0x120021, 0x120027,
  0x12002d, 0x180009, 0x18000c, 0x18000f, 0x180021,
  0x180024, 0x180027, 0x18002d, 0x180039, 0x18003c,
  0x18003f, 0x1e0009, 0x1e000f, 0x1e0021, 0x1e0027,
  0x1e002d, 0x1e0039, 0x1e003f, 0xc00060021, 0xc00060027,
  0xc0006002d, 0xc00120009, 0xc00120021, 0xc0012002d, 0xc00120039,
  0xc001e002d, 0x18002400120000, 0x18002400120003, 0x18002400120006, 0x18002400120009,
  0x1800240012000c, 0x1800240012000f, 0x18002400120012, 0x18002400120018, 0x1800240012001b,
  0x1800240012001e, 0x18002400120021, 0x18002400120024, 0x18002400120027, 0x1800240012002d,
  0x18002400120030, 0x18002400120033, 0x18002400120036, 0x18002400120039, 0x1800240012003c,
  0x1800240012003f, 0xc0012000900060021, 0xc001200090006002d, 0xc0012000900090021, 0xc0012000900090027,
  0xc001200090009002d, 0xc00120009001e002d]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert1 : closed [1, 3, 5] masks1 = true := by decide +kernel


/-- No finite-support assumption needed here: only the wedge must be white. -/
theorem confined {X Y : Int} {s : State} (hup : Y < s.pos.2)
    (hwhite : ∀ p, Inside X Y p → s.board p = false)
    (hstrip : ∀ t, Confinement X Y (run s t).pos) :
    ∀ t, Y - 5 < (run s t).pos.2 := by
  by_cases he : (X+Y)%2 = axisParity s
  · apply confined_aux (safe_of_closed (by decide +kernel) cert0) _ hup hwhite hstrip
    intro x hl hr hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · apply confined_aux (safe_of_closed (by decide +kernel) cert1) _ hup hwhite hstrip
    intro x hl hr hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem white_south {s : State} (hs : FiniteSupport s.board) :
    ∃ Y : Int, Y < s.pos.2 ∧ ∀ p : Point, p.2 ≤ Y → s.board p = false := by
  obtain ⟨cells, hcells⟩ := hs
  have lt : ∃ a : Int, ∀ p ∈ cells, a < p.2 := by
    clear hcells
    induction cells with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨min (q.2 - 1) a, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; omega
      · have := ha p h; omega
  obtain ⟨a,ha⟩ := lt
  refine ⟨min (s.pos.2 - 1) a, by omega, ?_⟩
  intro p hp
  cases hb : s.board p with
  | false => rfl
  | true => have := ha p (hcells p hb); omega

-- Reproduced from Structural40Coprime2a.bezout_nat to avoid importing
-- the entire frozen Structural29–40 chain just for this elementary identity.
theorem bezout_nat (a b : Nat) :
    ∃ x y : Int, (a : Int)*x + (b : Int)*y = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b; exact ⟨1, 0, by simp⟩
    obtain ⟨x, y, hxy⟩ := ih (a % b) (Nat.mod_lt a (by omega)) b
    refine ⟨y, x - (a / b : Nat)*y, ?_⟩
    have he : (a : Int) = (a % b : Nat) + (b : Int)*(a / b : Nat) := by
      exact_mod_cast (Nat.mod_add_div a b).symm
    have hg : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b) b]
    rw [hg]
    rw [he, Int.add_mul, Int.mul_sub]
    rw [Int.mul_assoc]
    omega

/-- Place the excluded cell immediately left of the top aperture on the
last lattice level strictly below the strip. Slide it as far south as needed. -/
theorem place {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) (L Y₀ : Int) :
    ∃ X Y : Int, Y ≤ Y₀ ∧ L - (Int.gcd a b : Int) ≤ a*(X-1)+b*Y ∧
      a*(X-1)+b*Y < L := by
  obtain ⟨u,v,huv⟩ := bezout_nat a.natAbs b.natAbs
  rw [← Int.eq_natAbs_of_nonneg (by omega : 0 ≤ a), ← Int.eq_natAbs_of_nonneg hb] at huv
  let g : Int := Int.gcd a b
  change a*u+b*v = g at huv
  have hg : 0 < g := by
    have hp := Int.gcd_pos_of_ne_zero_left b (by omega : a ≠ 0)
    dsimp [g]; omega
  let k := (L-1)/g
  have hk : L-g ≤ k*g ∧ k*g < L := by
    have hr := Int.emod_nonneg (L-1) (by omega : g ≠ 0)
    have hl := Int.emod_lt_of_pos (L-1) hg
    have he := Int.ediv_mul_add_emod (L-1) g
    dsimp [k]; omega
  let t := max (k*v-Y₀) 0
  have ht : k*v-Y₀ ≤ t*a := by
    have hi := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega)
      (show 0 ≤ t by dsimp [t]; omega)
    rw [Int.mul_one] at hi
    have : k*v-Y₀ ≤ t := by dsimp [t]; omega
    omega
  refine ⟨k*u + t*b + 1, k*v - t*a, by omega, ?_⟩
  have he : a*(k*u+t*b+1-1)+b*(k*v-t*a) = k*g := by
    rw [Int.add_sub_cancel, ← huv]
    simp only [Int.mul_add, Int.mul_sub]
    rw [Int.mul_left_comm a k u, Int.mul_left_comm b k v, Int.mul_left_comm a t b, Int.mul_left_comm b t a, Int.mul_comm b a]
    omega
  rw [he]
  exact hk

theorem wedge_geometry {a b X Y L U : Int} {p : Point} (ha : 0 < a)
    (hb : 0 ≤ b) (hle : b ≤ a)
    (hx : L - (Int.gcd a b : Int) ≤ a*(X-1)+b*Y)
    (hx' : a*(X-1)+b*Y < L) (hnarrow : U-L < 7*a - (Int.gcd a b : Int))
    (hl : L ≤ a*p.1+b*p.2) (hu : a*p.1+b*p.2 ≤ U) : Confinement X Y p := by
  intro _ htop
  constructor
  · by_cases hh : X ≤ p.1
    · exact hh
    have h1 := Int.mul_le_mul_of_nonneg_left (show p.1 ≤ X-1 by omega) (by omega : 0 ≤ a)
    have h2 := Int.mul_le_mul_of_nonneg_left htop hb
    omega
  · by_cases hh : p.1 < X + 6 + (Y - p.2)
    · exact hh
    have h1 := Int.mul_le_mul_of_nonneg_left
      (show (X-1)+7+(Y-p.2) ≤ p.1 by omega) (by omega : 0 ≤ a)
    have h2 := Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ Y-p.2 by omega)
    rw [Int.mul_add, Int.mul_add, Int.mul_sub a Y p.2, Int.mul_comm a 7] at h1
    rw [Int.mul_sub, Int.mul_sub] at h2
    omega

/-- No periodicity assumption: a lower bound for every south-unbounded
finite-support run uniformly confined between two parallel levels. -/
theorem south_width {a b L U : Int} {s : State} (ha : 0 < a) (hb : 0 ≤ b)
    (hle : b ≤ a) (hf : FiniteSupport s.board)
    (hs : ∀ Y : Int, ∃ t, (run s t).pos.2 ≤ Y)
    (hstrip : ∀ t, L ≤ a*(run s t).pos.1 + b*(run s t).pos.2 ∧
      a*(run s t).pos.1 + b*(run s t).pos.2 ≤ U) :
    7*a - (Int.gcd a b : Int) ≤ U-L := by
  by_cases hw : U - L < 7*a - (Int.gcd a b : Int)
  · obtain ⟨Y₀, hp, hwhite⟩ := white_south hf
    obtain ⟨X,Y,hY,hx,hx'⟩ := place ha hb L Y₀
    obtain ⟨t,ht⟩ := hs (Y-5)
    have hh := confined (s := s) (X := X) (Y := Y) (by omega)
      (fun p hi => hwhite p (Int.le_trans hi.2.1 hY))
      (fun j => wedge_geometry ha hb hle hx hx' hw (hstrip j).1 (hstrip j).2) t
    omega
  · omega

/-- A positive southward translation gives arbitrarily negative heights. -/
theorem south_unbounded {s : State} {P : Nat} {v : Point}
    (h : HighwayFrom s 0 P v) (hv : v.2 < 0) :
    ∀ Y : Int, ∃ t, (run s t).pos.2 ≤ Y := by
  have hd : ∀ k : Nat, (run s (P*k)).pos.2 ≤ s.pos.2 - k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have he := congrArg Prod.snd ((h (P*k) (Nat.zero_le _)).1)
      change (run s (P*k+P)).pos.2 = (run s (P*k)).pos.2 + v.2 at he
      rw [Nat.mul_succ]
      omega
  intro Y
  refine ⟨P*(s.pos.2-Y).toNat, ?_⟩
  have := hd (s.pos.2-Y).toNat
  omega

/-- Direct word-level bound: only the first P phases need to stay in range.
No primitivity, coprimality, rotation-of-phase, or periodicity beyond P. -/
theorem consistent_width {a b L U : Int} {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 ≤ b) (hle : b ≤ a)
    (hc : ConsistentWord P w) (hd : wordDrift P w = (b,-a))
    (hstrip : ∀ i, i < P → L ≤ a*(wordPos w i).1 + b*(wordPos w i).2 ∧
      a*(wordPos w i).1 + b*(wordPos w i).2 ≤ U) :
    7*a - (Int.gcd a b : Int) ≤ U-L := by
  have hp : 0 < P := by
    cases P with
    | zero => have := hc.2.1; exact False.elim (this rfl)
    | succ n => omega
  apply south_width ha hb hle (wordRealization_finite P w)
    (south_unbounded (hc.realization_highway hp) (by rw [hd]; change -a < 0; omega))
  intro t
  rw [hc.realization_run hp]
  let j := P*(2*P)+t
  change L ≤ a*(wordPos (repeatWord P w) j).1+b*(wordPos (repeatWord P w) j).2 ∧
    a*(wordPos (repeatWord P w) j).1+b*(wordPos (repeatWord P w) j).2 ≤ U
  have hj := Nat.mod_lt j hp
  have hf : wordPos (repeatWord P w) (j%P) = wordPos w (j%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hj))
  have hs := hstrip _ hj
  rw [repeatWord_position hc.1 j, hf, hd]
  simp only [addPoint, scalePoint, Int.mul_neg, Int.mul_add]
  rw [Int.mul_left_comm a _ b, Int.mul_left_comm b _ a, Int.mul_comm b a]
  omega

#print axioms safe_of_closed
#print axioms idx_inj
#print axioms agree_flip
#print axioms agree_above
#print axioms inv_bound
#print axioms move_x
#print axioms move_y
#print axioms check_above
#print axioms inv_step
#print axioms confined_aux
#print axioms cert0
#print axioms cert1
#print axioms confined
#print axioms white_south
#print axioms bezout_nat
#print axioms place
#print axioms wedge_geometry
#print axioms south_width
#print axioms south_unbounded
#print axioms consistent_width

end LangtonsAnt.FreshWedge
