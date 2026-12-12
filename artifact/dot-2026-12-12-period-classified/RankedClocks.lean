import TwoCellDiagonalRank

/-!
# Rank-sorted clocks on the two-cell diagonal cylinder

For drift (2,-2), normalize each phase by subtracting 104 times
the horizontal lift. This keeps the clock invariant when the phase
is shifted to another period. At each layer the two lanes are sorted
by this clock. Their visit bits alternate, their times are separated
by at least four, and each directed edge has a fixed clock offset.
The same representation can be read inward from either wall.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

structure Word104 where
  read : Nat → Bool
  ok : ConsistentWord 104 read
  drift : wordDrift 104 read = (2,-2)

/-- The two bits specify whether the incoming / outgoing edge points to
the already processed side of the layer. -/
structure Event (α : Type) where
  time : α
  enters : Bool
  exits : Bool
  deriving Repr, DecidableEq

abbrev Row (α : Type) := Bool → List (Event α)
abbrev Ports (α : Type) := Bool → Bool → List α

def port (near arr : Bool) (xs : List (Event α)) : List α :=
  (xs.filter fun e => (if arr then e.enters else e.exits) == near).map Event.time

def ports (near : Bool) (row : Row α) : Ports α :=
  fun arr lane => port near arr (row lane)

def Alternating (p : Bool) : List (Event α) → Prop
  | [] => True
  | e :: xs => e.exits = (e.enters ^^ p) ∧ Alternating (!p) xs

def Gapped (xs : List (Event Int)) : Prop :=
  xs.Pairwise fun a b => a.time + 4 ≤ b.time

def Legal (p : Bool) (row : Row Int) : Prop :=
  ∀ r, Alternating p (row r) ∧ Gapped (row r)

theorem alternating_iff (xs : List (Event α)) (p : Bool) :
    Alternating p xs ↔ ∀ (k : Nat) (_hk : k < xs.length),
      xs[k].exits = (xs[k].enters ^^ (p ^^ decide (k % 2 = 1))) := by
  induction xs generalizing p with
  | nil => simp [Alternating]
  | cons e xs ih =>
    rw [Alternating, ih]
    have eq (k : Nat) :
        ((!p) ^^ decide (k % 2 = 1)) = (p ^^ decide ((k+1) % 2 = 1)) := by
      by_cases h : k % 2 = 1
      · simp [h, show (k + 1) % 2 ≠ 1 by omega]
      · simp [h, show (k + 1) % 2 = 1 by omega]
    constructor
    · rintro ⟨he, ht⟩ (_|k) hk
      · simpa using he
      · rw [List.getElem_cons_succ, ← eq]
        exact ht k (by simpa using hk)
    · intro h
      refine ⟨by have hi := h 0 (by simp); change e.exits = (e.enters ^^ (p ^^ false)) at hi; simpa using hi, ?_⟩
      intro k hk
      rw [eq]
      exact h (k+1) (by simpa using hk)

def parity (t : Int) := decide (t % 2 = 0)
def sign (side : Bool) : Int := if side then 1 else -1

namespace Word104

variable (w : Word104)

def clock (i : Nat) := Drift.stableTime (2,-2) 104 w.read i

private theorem horizontal_clock (i : Nat) :
    (2 * (wordPos w.read i).1 -
      (if (inDir w.read i).horizontal then (1 : Int) else 0) - (i : Int)) % 4 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (2 * (move (wordPos w.read i) (turn (w.read i) (inDir w.read i))).1 -
      (if (turn (w.read i) (inDir w.read i)).horizontal then (1 : Int) else 0) -
      ((i+1 : Nat) : Int)) % 4 = 0
    cases hd : inDir w.read i <;> cases hc : w.read i <;>
      simp only [hd, turn, Bool.false_eq_true, ↓reduceIte, Direction.horizontal,
        Direction.left, Direction.right, move] at ih ⊢ <;> omega

private theorem gap {i j : Nat} {t : Int} {r : Bool}
    (hi : i ∈ classPhases2 104 w.read t r) (hj : j ∈ classPhases2 104 w.read t r)
    (hij : Drift.stableRank 104 w.read i < Drift.stableRank 104 w.read j) :
    w.clock i + 4 ≤ w.clock j := by
  obtain ⟨hi', hci⟩ := Drift.mem_classPhases.mp hi
  obtain ⟨hj', hcj⟩ := Drift.mem_classPhases.mp hj
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt w.drift
    drift_two_negTwo_ne_zero hi' hj' (hci.trans hcj.symm)).mp hij
  have xi := w.horizontal_clock i
  have xj := w.horizontal_clock j
  obtain ⟨_, hti, hri⟩ := mem_classPhases2.mp hi
  obtain ⟨_, htj, hrj⟩ := mem_classPhases2.mp hj
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  unfold clock
  unfold Drift.stableTime at hlt ⊢
  cases r
  · rw [lane_eq_false_iff] at hri hrj
    omega
  · simp only [lane, decide_eq_true_eq] at hri hrj
    omega

private theorem rank_spec {k : Nat} {t : Int} {r : Bool}
    (hk : k < classMult 104 w.read t r) :
    phaseOfRank 104 w.read t r k ∈ classPhases2 104 w.read t r ∧
    Drift.stableRank 104 w.read (phaseOfRank 104 w.read t r k) = k := by
  obtain ⟨i, hi, he⟩ := Drift.stableRank_surjective_on_class
    (c := classRep t r) w.drift drift_two_negTwo_ne_zero hk
  let l := (classPhases2 104 w.read t r).filter fun j =>
    decide (Drift.stableRank 104 w.read j = k)
  have h : i ∈ l := List.mem_filter.mpr ⟨hi, decide_eq_true he⟩
  have hh : l.headD 0 ∈ l := by
    cases hl : l with
    | nil => exact False.elim (List.ne_nil_of_mem h hl)
    | cons a tl => exact List.mem_cons_self
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hh
  exact ⟨ha, of_decide_eq_true hb⟩

theorem mem_ranked {i : Nat} {t : Int} {r : Bool}
    (hi : i ∈ rankedClassPhases 104 w.read t r) :
    i ∈ classPhases2 104 w.read t r := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
  exact (w.rank_spec (List.mem_range.mp hk)).1

theorem ranked_perm (t : Int) (r : Bool) :
    (rankedClassPhases 104 w.read t r).Perm (classPhases2 104 w.read t r) := by
  have h := (Drift.stableRank_map_perm_range (c := classRep t r)
    w.drift drift_two_negTwo_ne_zero).symm.map (phaseOfRank 104 w.read t r)
  rw [List.map_map] at h
  have he :
      (classPhases2 104 w.read t r).map (phaseOfRank 104 w.read t r ∘
        Drift.stableRank 104 w.read) = classPhases2 104 w.read t r := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have hk := Drift.stableRank_lt_class_length w.drift drift_two_negTwo_ne_zero hi
    obtain ⟨ha, hb⟩ := w.rank_spec (t := t) (r := r) hk
    exact Drift.stableRank_injective_on_class w.drift drift_two_negTwo_ne_zero ha hi hb
  exact h.trans (List.Perm.of_eq he)

def event (side : Bool) (i : Nat) : Event Int :=
  ⟨w.clock i, alpha w.read i == side, beta w.read i == side⟩

def row (side : Bool) (t : Int) : Row Int :=
  fun r => (rankedClassPhases 104 w.read t r).map (w.event side)

private theorem exits {t : Int} {r : Bool} {i : Nat} (s : Bool)
    (hi : i ∈ classPhases2 104 w.read t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank 104 w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (mem_classPhases2.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (mem_classPhases2.mp hi).2.1]
    by_cases h : t % 2 = 0
    · simp [parity, h]
    · simp [parity, show t % 2 = 1 by omega]
  rw [hp]
  exact eq (inDir w.read i) (w.read i)

theorem legal (side : Bool) (t : Int) : Legal (parity t) (w.row side t) := by
  intro r
  constructor
  · rw [alternating_iff]
    intro k hk
    simp only [row, rankedClassPhases, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := w.rank_spec hk
    simp only [row, rankedClassPhases, List.getElem_map, List.getElem_range]
    simpa only [he] using w.exits side hi
  · rw [Gapped, row, rankedClassPhases, List.pairwise_map, List.pairwise_map,
      List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hi hj
    obtain ⟨hi, ei⟩ := w.rank_spec hi
    obtain ⟨hj, ej⟩ := w.rank_spec hj
    exact w.gap hi hj (by rw [ei, ej]; exact hij)

end Word104
end LangtonsAnt.RankPorts
