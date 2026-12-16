import CornerMemory

/-!
# The finite one-gap catalogue test
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

def depart (b : Bool) (d : Nat) : Nat :=
  if b then 16*(1+d) else 1+d

def lastLag (b : Bool) (j : Nat) := if b then j/16-1 else j-1

def legal (m : Nat) (b : Bool) (d : Nat) : Bool :=
  Nat.beq (Nat.mod d 2) (Nat.mod m 2) &&
  bif b then Nat.ble (Nat.add d 2) m else Nat.ble 1 d && Nat.ble d m

/-- The second countdown coordinate bound excludes paths that cannot
reach the next fresh line in the ticks remaining. -/
def gate (m : Nat) (b : Bool) (n j : Nat) : Bool :=
  let x := Nat.mod j 16
  let y := Nat.div j 16
  Nat.ble 1 x && Nat.ble 1 y && Nat.ble (Nat.add x y) (Nat.add m 2) &&
    Nat.ble (bif b then x else y) (Nat.add 1 (Nat.div (Nat.sub n 1) 2))

def jump (j d : Nat) : Nat :=
  bif Nat.beq d 0 then Nat.sub j 1 else
  bif Nat.beq d 1 then Nat.sub j 16 else
  bif Nat.beq d 2 then Nat.add j 1 else Nat.add j 16

/-- The claim takes an arbitrary lookup key, outgoing lag, and computed
partial assignment. It need not be injective: soundness checks the actual
assignment, not just the key. -/
abbrev Claim := Nat → Nat → Note → Bool

def terminal (m : Nat) (b : Bool) (claim : Claim) (j k : Nat) (a : Note) : Bool :=
  let e := lastLag b j
  !(legal m (!b) e && Nat.beq (depart b e) j) || claim k e a

def fork (m : Nat) (b : Bool) (n j d k : Nat) (a : Note)
    (next : Nat → Nat → Nat → Note → Bool) : Bool :=
  !(gate m b n j) ||
    let r := Nat.mod (Nat.add d 1) 4
    let l := Nat.mod (Nat.add d 3) 4
    let w := Nat.add k k
    (a.post.o.testBit j || next (jump j r) r w (a.touch j false)) &&
    (a.post.z.testBit j || next (jump j l) l (Nat.add w 1) (a.touch j true))

def scan (m : Nat) (b : Bool) (claim : Claim) : Nat → Nat → Nat → Nat → Note → Bool
  | 0, j, _, k, a => terminal m b claim j k a
  | n+1, j, d, k, a => fork m b (n+1) j d k a (scan m b claim n)

def inspect (m : Nat) (b : Bool) (d : Nat) (claim : Claim) : Bool :=
  scan m b claim (delay m) (launch b d) (code (face b)) 0 ⟨blank,fresh b⟩

variable {X Y : Int} {s : State} {b : Bool} {m d j n i : Nat}

theorem allowed.bound (h : allowed m b d) : d≤m := by
  cases b <;> simp only [allowed,Bool.false_eq_true,ite_true,ite_false] at h <;> omega

theorem legal_of_allowed (h : allowed m b d) : legal m b d=true := by
  cases b <;> simp only [allowed,legal,Bool.false_eq_true,ite_true,ite_false,
    Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Bool.cond_true,Bool.cond_false] at h ⊢ <;>
    exact h

theorem depart_point (h : d≤12) :
    point X Y (depart b d) = launchPoint (!b) (nextX b X) (nextY b Y) d := by
  cases b <;> simp only [point,depart,launchPoint,nextX,nextY,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq] <;> omega

theorem last_depart (b : Bool) (d : Nat) : lastLag b (depart b d)=d := by
  cases b <;> simp only [lastLag,depart,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem gate_iff : gate m b n j=true ↔
    1≤j%16 ∧ 1≤j/16 ∧ j%16+j/16≤m+2 ∧ (if b then j%16 else j/16)≤1+(n-1)/2 := by
  cases b <;> simp only [gate,Bool.and_eq_true,Nat.ble_eq,Bool.cond_true,Bool.cond_false,
    Bool.false_eq_true,ite_true,ite_false,and_assoc] <;> rfl

theorem Interval.gate (h : Interval m b s X Y) (hi : i<delay m)
    (hp : (run s i).pos=point X Y j) : Corner.gate m b (delay m-i) j=true := by
  have ht := h.cone hi
  have hu := h.depth hi
  rw [hp] at ht hu
  rw [gate_iff]
  cases b <;> simp only [point,u,v,Bool.false_eq_true,ite_true,ite_false] at ht hu ⊢ <;> omega

theorem jump_move (hm : m≤12) (hg : gate m b n j=true) (d : Direction) :
    move (point X Y j) d=point X Y (jump j (code d)) := by
  have h := gate_iff.mp hg
  have he : jump j (code d)=(match d with
      | .north => j+16 | .south => j-16 | .west => j+1 | .east => j-1) := by cases d <;> rfl
  rw [he]
  cases d <;> simp only [point,move,Prod.mk.injEq] <;> omega

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.legal_of_allowed
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.depart_point
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Interval.gate
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.jump_move
