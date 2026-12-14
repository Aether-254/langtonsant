import DelayRank
import RankedSlots

/-!
# Three ordered lanes for drift (3,−3)

The transverse layer is x+y. Each choice of an origin on the cyclic
three-lane quotient gives a different but equivalent numbering of the
visits. A seam at the opposite wall inserts 134-P idle ticks. The clock
also adds 12 times the layer so every horizontal wrap fits in a slot.
-/
namespace LangtonsAnt.RankPorts.Triad
open Delay (ranked)

inductive Rail where
  | red | blue | gold
  deriving DecidableEq, Repr

namespace Rail

def val : Rail → Int | .red => 0 | .blue => 1 | .gold => 2

def next : Rail → Rail | .red => .blue | .blue => .gold | .gold => .red
def prev : Rail → Rail | .red => .gold | .blue => .red | .gold => .blue
def turnBy (r : Rail) : Rail → Rail | .red => r | .blue => r.next | .gold => r.prev

theorem val_bounds (r : Rail) : 0 ≤ r.val ∧ r.val < 3 := by cases r <;> decide

end Rail

def vector : Point := (3,-3)

theorem nz : vector ≠ (0,0) := by decide

def cell (a : Rail) (t : Int) (r : Rail) : Point :=
  (a.val + r.val, t - (a.val + r.val))

def rail (a : Rail) (p : Point) : Rail :=
  let z := (p.1-a.val)%3
  if z=0 then .red else if z=1 then .blue else .gold

theorem rail_eq (a : Rail) (p : Point) (r : Rail) :
    rail a p = r ↔ (p.1-a.val)%3 = r.val := by
  generalize hz : (p.1-a.val)%3 = z
  unfold rail
  rw [hz]
  have h : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases h with rfl | rfl | rfl <;> cases r <;> decide

theorem same_cell (a : Rail) (p : Point) (t : Int) (r : Rail) :
    Drift.SameClass vector p (cell a t r) ↔ layer p = t ∧ rail a p = r := by
  rw [rail_eq]
  constructor
  · rintro ⟨z,h⟩
    simp [vector, layer, weight, cell, addPoint, scalePoint] at h ⊢
    have := r.val_bounds
    omega
  · rintro ⟨h,g⟩
    refine ⟨-((p.1-a.val)/3),?_⟩
    simp [vector, layer, weight, cell, addPoint, scalePoint] at h ⊢
    omega

abbrev Row (α : Type) := Rail → List (Event α)
abbrev Ports (α : Type) := Bool → Rail → List α

def ports (near : Bool) (r : Row α) : Ports α :=
  fun a k => port near a (r k)

def Legal (p : Bool) (row : Row Int) : Prop :=
  ∀ r, Alternating p (row r) ∧ Gapped (row r)

structure Word where
  P : Nat
  read : Nat → Bool
  ok : ConsistentWord P read
  drift : wordDrift P read = vector
  cap : P ≤ 134
  cut : Nat
  cut_lt : cut < P
  anchor : Rail

namespace Word
variable (w : Word)

def cutLayer := layer (wordPos w.read w.cut)

def aliasTime (i : Nat) : Nat := i + (if w.cut ≤ i then 134-w.P else 0)

def lift (p : Point) := (p.1-w.anchor.val)/3

def clock (i : Nat) : Int :=
  (w.aliasTime i : Int) - 134 * w.lift (wordPos w.read i) + 12 * layer (wordPos w.read i)

def ids (t : Int) (r : Rail) := ranked vector w.P w.read (cell w.anchor t r)

theorem ids_iff {i : Nat} {t : Int} {r : Rail} :
    i ∈ w.ids t r ↔ i < w.P ∧ layer (wordPos w.read i) = t ∧
      rail w.anchor (wordPos w.read i) = r := by
  rw [ids, (Delay.ranked_perm w.drift nz _).mem_iff, Drift.mem_classPhases, same_cell]

theorem pos : 0 < w.P := Nat.zero_lt_of_lt w.cut_lt

theorem zero : layer (wordDrift w.P w.read) = 0 := by rw [w.drift]; rfl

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

theorem period : w.P % 4 = 2 := by
  have hx : (wordPos w.read w.P).1 = 3 := congrArg Prod.fst w.drift
  have hh : inDir w.read w.P = .north := w.ok.1
  have ha := w.horizontal_clock w.P
  rw [hx,hh] at ha
  simp [Direction.horizontal] at ha
  omega

private theorem monotone {i j : Nat} (hi : i < w.P) (hj : j < w.P)
    (h : Drift.stableTime vector w.P w.read i < Drift.stableTime vector w.P w.read j)
    (hr : w.lift (wordPos w.read i) - w.lift (wordPos w.read j) =
      Drift.lift vector (wordPos w.read i) - Drift.lift vector (wordPos w.read j)) :
    (w.aliasTime i : Int) - 134*w.lift (wordPos w.read i) <
      (w.aliasTime j : Int) - 134*w.lift (wordPos w.read j) := by
  let a := Drift.lift vector (wordPos w.read i)
  let b := Drift.lift vector (wordPos w.read j)
  change (i : Int) - w.P * a < (j : Int) - w.P * b at h
  have hlim := w.cap
  unfold aliasTime
  by_cases h₁ : b < a
  · split <;> split <;> omega
  · by_cases h₂ : b = a
    · rw [h₂] at h
      split <;> split <;> omega
    · have hh : a+1 ≤ b := by omega
      have he := Int.mul_le_mul_of_nonneg_left hh (show 0 ≤ (w.P : Int) by omega)
      rw [Int.mul_add, Int.mul_one] at he
      omega

private theorem gap {i j : Nat} {t : Int} {r : Rail}
    (hi : i ∈ w.ids t r) (hj : j ∈ w.ids t r)
    (hij : Drift.stableRank w.P w.read i < Drift.stableRank w.P w.read j) :
    w.clock i + 4 ≤ w.clock j := by
  obtain ⟨hi', hti, hri⟩ := w.ids_iff.mp hi
  obtain ⟨hj', htj, hrj⟩ := w.ids_iff.mp hj
  have hci := (same_cell _ _ _ _).mpr ⟨hti,hri⟩
  have hcj := (same_cell _ _ _ _).mpr ⟨htj,hrj⟩
  have hlt := (Drift.stableRank_lt_iff_stableTime_lt w.drift nz hi' hj'
    (hci.trans hcj.symm)).mp hij
  have xi := w.horizontal_clock i
  have xj := w.horizontal_clock j
  rw [inDir_horizontal_eq, hti] at xi
  rw [inDir_horizontal_eq, htj] at xj
  rw [rail_eq] at hri hrj
  have hr : w.lift (wordPos w.read i) - w.lift (wordPos w.read j) =
      Drift.lift vector (wordPos w.read i) - Drift.lift vector (wordPos w.read j) := by
    obtain ⟨z,hz⟩ := hci.trans hcj.symm
    have hx := congrArg Prod.fst hz
    simp [lift, vector, Drift.lift, addPoint, scalePoint] at hx ⊢
    omega
  have hl := w.monotone hi' hj' hlt hr
  have hp := w.period
  have hlim := w.cap
  unfold clock
  rw [hti,htj]
  unfold lift aliasTime at hl ⊢
  split at hl <;> split at hl <;> simp_all only [↓reduceIte] <;> omega

def event (side : Bool) (i : Nat) : Event Int :=
  ⟨w.clock i, alpha w.read i == side, beta w.read i == side⟩

def row (side : Bool) (t : Int) : Row Int :=
  fun r => (w.ids t r).map (w.event side)

private theorem exits {t : Int} {r : Rail} {i : Nat} (s : Bool)
    (hi : i ∈ w.ids t r) :
    (w.event s i).exits = ((w.event s i).enters ^^
      (parity t ^^ decide (Drift.stableRank w.P w.read i % 2 = 1))) := by
  rw [← Drift.consistentWord_stableRank_color w.ok (w.ids_iff.mp hi).1]
  have eq (d : Direction) (b : Bool) :
      (decide (turn b d = .north ∨ turn b d = .east) == s) =
      ((decide (d = .south ∨ d = .west) == s) ^^ ((!d.horizontal) ^^ b)) := by
    cases d <;> cases b <;> cases s <;> rfl
  have hp : parity t = !(inDir w.read i).horizontal := by
    rw [inDir_horizontal_eq, (w.ids_iff.mp hi).2.1]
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
    simp only [row, ids, ranked, List.length_map, List.length_range] at hk
    obtain ⟨hi, he⟩ := Delay.atRank_ok w.drift nz hk
    simp only [row, ids, ranked, List.getElem_map, List.getElem_range]
    have hm := (Delay.ranked_perm w.drift nz _).mem_iff.mpr hi
    have hx := w.exits (t:=t) (r:=r) side hm
    change Drift.stableRank w.P w.read (Delay.atRank vector w.P w.read (cell w.anchor t r) k) = k at he
    rw [he] at hx
    exact hx
  · rw [Gapped, row, List.pairwise_map]
    exact (Delay.ranked_lt w.drift nz _).imp_of_mem
      (fun {_ _} hi hj h => w.gap (t:=t) (r:=r) hi hj h)

theorem clock_small {i : Nat} (hi : i < w.P) :
    Small (w.clock i) := by
  have hx (n : Nat) :
      let lim := (n : Int) + (if (inDir w.read n).horizontal then 1 else 0);
      -lim ≤ 2*(wordPos w.read n).1 ∧ 2*(wordPos w.read n).1 ≤ lim := by
    induction n with
    | zero => exact ⟨Int.le_refl _, Int.le_refl _⟩
    | succ n ih =>
      have he : inDir w.read (n+1) = turn (w.read n) (inDir w.read n) := rfl
      have hm : wordPos w.read (n+1) = move (wordPos w.read n) (inDir w.read (n+1)) := rfl
      rw [hm, he]
      cases hd : inDir w.read n <;> cases hb : w.read n <;>
        simp [hd, turn, Direction.right, Direction.left, Direction.horizontal, move] at ih ⊢ <;>
        omega
  have hx' := hx i
  have hl := w.cap
  have hy := wordPos_bounds w.read i
  have hw := w.anchor.val_bounds
  unfold clock lift aliasTime Small layer weight
  dsimp only at hx'
  split at hx' <;> split <;> omega

end Word
end LangtonsAnt.RankPorts.Triad
