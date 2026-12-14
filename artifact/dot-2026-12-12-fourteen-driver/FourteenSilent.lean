import FourteenShift

/-!
# A deterministic walk inside one western observer

An exterior cell gives no information on its own. All ways to enter
the observed triangle must therefore be closed under iteration. The
separate direct-return condition records an immediate bounce that does
not cross the triangle when its porch is not in this observer.
-/
namespace LangtonsAnt.Fourteen.Corner
set_option maxHeartbeats 0

inductive Reply where
  | wall
  | outside (m : Nat)
  | launch (a m : Nat)
  | timeout
  deriving Repr, DecidableEq

def walk (high : Bool) : Nat → Nat → Int → Int → Direction → Reply
  | 0, _, _, _, _ => .timeout
  | k+1, m, x, y, d =>
    if x+y<0 ∨ 14<x+y then .wall
    else if x=y then
      .launch ((x+y).toNat - (if m.testBit (index high (x-1) y) then 1 else 0)) m
    else if Inside high x y then
      let i := index high x y
      let d' := turn (m.testBit i) d
      let p := move (x,y) d'
      walk high k (m ^^^ 2^i) p.1 p.2 d'
    else .outside m

abbrev Exterior := Nat → Prop
abbrev Frontier := Nat → Nat → Prop

def Accepted (Q : Exterior) (F : Frontier) : Reply → Prop
  | .wall => True
  | .outside m => Q m
  | .launch a m => F a m
  | .timeout => False

def Ready (high : Bool) (Q : Exterior) (F : Frontier) (m : Nat) (x y : Int) (d : Direction) : Prop :=
  ∃ k, Accepted Q F (walk high k m x y d)

def Holds (high : Bool) (Q : Exterior) (F : Frontier) (m : Nat) (x y : Int) (d : Direction) : Prop :=
  Ready high Q F m x y d ∧ (¬Inside high x y → x+1=y → d=.north → F (x+y).toNat m)

def surface (high : Bool) (i : Nat) : Point :=
  if high then (4,6+2*(i:Int)) else (2*(i:Int)-2,3)

def inward (high : Bool) : Direction := if high then .east else .south

structure Closed (high : Bool) (Q : Exterior) (F : Frontier) : Prop where
  entry : ∀ m, Q m → ∀ i : Nat, i<3 →
    Ready high Q F m (surface high i).1 (surface high i).2 (inward high)
  omitted : ∀ m, Q m → ∀ j : Nat, 1≤j → j≤7 →
    ¬ Inside high ((j:Int)-1) j → F (2*j) m

variable {high : Bool} {x y : Int} {m : Nat} {Q : Exterior} {F : Frontier} {d : Direction}

theorem Ready.of_exterior (hq : Q m) (hw : x<y) (ho : ¬ Inside high x y) :
    Ready high Q F m x y d := by
  refine ⟨1,?_⟩
  rw [walk]
  split
  · exact True.intro
  · rw [ite_eq_right (Int.ne_of_lt hw)]
    exact hq

theorem Ready.exterior (hr : Ready high Q F m x y d)
    (hw : x<y) (ho : ¬ Inside high x y) (hb : 0≤x+y ∧ x+y≤14) :
    Q m := by
  obtain ⟨k,hk⟩ := hr
  cases k with
  | zero => exact False.elim hk
  | succ k =>
    rw [walk,ite_eq_right (by omega : ¬(x+y<0 ∨ 14<x+y)),
      ite_eq_right (Int.ne_of_lt hw),ite_eq_right ho] at hk
    exact hk

theorem Ready.launch (hr : Ready high Q F m x y d)
    (he : x=y) (hb : 0≤x+y ∧ x+y≤14) :
    F ((x+y).toNat - (if m.testBit (index high (x-1) y) then 1 else 0)) m := by
  obtain ⟨k,hk⟩ := hr
  cases k with
  | zero => exact False.elim hk
  | succ k =>
    rw [walk,ite_eq_right (by omega : ¬(x+y<0 ∨ 14<x+y)),ite_eq_left he] at hk
    exact hk

theorem Ready.next (hr : Ready high Q F m x y d) (hi : Inside high x y) :
    let i := index high x y
    let e := turn (m.testBit i) d
    let p := move (x,y) e
    Ready high Q F (m ^^^ 2^i) p.1 p.2 e := by
  obtain ⟨k,hk⟩ := hr
  cases k with
  | zero => exact False.elim hk
  | succ k =>
    have hb : ¬(x+y<0 ∨ 14<x+y) := by unfold Inside at hi;omega
    rw [walk,ite_eq_right hb,ite_eq_right (Int.ne_of_lt hi.1),ite_eq_left hi] at hk
    exact ⟨k,hk⟩

end LangtonsAnt.Fourteen.Corner
