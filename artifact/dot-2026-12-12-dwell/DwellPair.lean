import DwellGrowth

/-!
# Two opposite cuts can share one spatial budget

At each depth strictly below the centre the two paying half-strips are
disjoint. Charging both to a common endpoint ledger avoids a factor
of two; monotonicity ensures each paying cell costs at most a(k).
-/

namespace LangtonsAnt.S120.Dwell
open Incidence

variable {s : State} {N q k : Nat} {B : Int}

def inside (s : State) (N : Nat) (B : Int) (q : Nat) : Prop :=
  ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B + 2 * q

def price (t : Bool) (L : Int) (p : Point) :=
  if orient t (weight p) ≤ L then Motif.weight (L - orient t (weight p)).toNat else 0

theorem income_price (t : Bool) (L : Int) (s : State) :
    income t L s = (price t L s.pos : Int) * gain false s := by
  have he : gain false s = gain t s := by rw [gain_here, gain_here]
  rw [he, income, price]
  unfold z
  split
  · rw [Motif.payment, gain]
    split <;> simp
  · simp

def upper (B : Int) (q : Nat) := -(B + 2*q)

def pair (B : Int) (q k : Nat) (p : Point) :=
  price false (B+k) p + price true (upper B q + k) p

theorem pair_le (hk : k < q) (p : Point)
    (hp : B ≤ weight p ∧ weight p ≤ B + 2*q) : pair B q k p ≤ Motif.weight k := by
  simp only [pair, price, orient, upper, Bool.false_eq_true, ite_false, ite_true]
  split
  · rw [ite_eq_right (by omega), Nat.add_zero]
    apply weight_mono
    omega
  · rw [Nat.zero_add]
    split
    · apply weight_mono
      omega
    · omega

def CoversAll (s : State) (N : Nat) (cs : List Point) :=
  ∀ p, gained s N p → p ∈ cs

theorem income_pair (hs : inside s N B q) (hk : k < q) {cs : List Point} (h : CoversAll s N cs) :
    Motif.total N (fun i => income false (B+k) (run s i)) +
      Motif.total N (fun i => income true (upper B q+k) (run s i)) ≤
        ↑(cs.length * Motif.weight k) := by
  rw [← Motif.total_add]
  have he (a : State) :
      income false (B+k) a + income true (upper B q + k) a =
      (pair B q k a.pos : Int) * gain false a := by
    rw [income_price, income_price, pair, Int.natCast_add, Int.add_mul]
  rw [Motif.total_eq (fun i _ => he (run s i))]
  apply spatial_bound false _ s N _ _ cs (fun p _ => h p)
  exact fun i hi => pair_le hk _ (hs i (by omega))

theorem inside.above (hs : inside s N B q) (i : Nat) (hi : i ≤ N) :
    B ≤ z false (run s i) := (hs i hi).1

theorem inside.below (hs : inside s N B q) (i : Nat) (hi : i ≤ N) :
    upper B q ≤ z true (run s i) := by
  have h := (hs i hi).2
  change -(B + 2*q) ≤ -weight (run s i).pos
  omega

theorem traffic_pair (hs : inside s N B q) (hk : k < q) {cs : List Point}
    (h : CoversAll s N cs) :
    traffic false (B+k) s N + traffic true (upper B q+k) s N + 4 ≤
      ↑((cs.length + 12) * Motif.weight k) := by
  have hl := traffic_incomes false B k hs.above
  have hu := traffic_incomes true (upper B q) k hs.below
  have he := income_pair hs hk h
  rw [Nat.add_mul]
  omega

theorem inward_pair (hs : inside s N B q) {cs : List Point} (h : CoversAll s N cs) :
    inward false (B+q) s N + inward true (-(B+q)) s N + q * 4 ≤
      ↑((cs.length + 12) * tot q Motif.weight) := by
  rw [show -(B + (q:Int)) = upper B q + q by unfold upper; omega,
    inward_eq false B q (fun i hi => hs.above i (by omega)),
    inward_eq true (upper B q) q (fun i hi => hs.below i (by omega)), ← total_const,
    ← Motif.total_add, ← Motif.total_add, tot_mul, ← Motif.total_nat]
  exact Motif.total_le fun _ hk => traffic_pair hs hk h

/-- Total Hamming version. It suffices to count endpoint changes
which consume a credit; newly funded cells carry no charge. -/
theorem hamming_bound (hs : inside s N B q) {cs : List Point} (h : CoversAll s N cs) :
    N + 7*q ≤ 2 * ((cs.length + 12) * tot q Motif.weight) := by
  have ha := inward_pair hs h
  have hd := distance_run (B+q) s N
  have hn := hs N (by omega)
  unfold distance at hd
  split at hd <;> split at hd <;> omega

end LangtonsAnt.S120.Dwell
