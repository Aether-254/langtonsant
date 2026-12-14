import FourteenCore

/-!
# Certifying western observer frontiers

A panel packs one exterior set index followed by fourteen launch set
indices.  Its basic (exterior) closure can be shared by many panels.
A lift proves inclusion of every basic launch lane in the requested
panel. Every set index is decoded through the supplied bitset dictionary.
-/
namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0

abbrev Sets := Nat → Nat

def slot (p i : Nat) : Nat := (p >>> (16*i)) &&& 65535
def bits (S : Sets) (p i : Nat) : Nat := S (slot p i)
def exterior (S : Sets) (p : Nat) : Exterior := fun m => (bits S p 0).testBit m=true
def frontier (S : Sets) (p : Nat) : Frontier :=
  fun a m => 1≤a ∧ a≤14 ∧ (bits S p a).testBit m=true

def accepted (S : Sets) (p : Nat) : Reply → Bool
  | .wall => true
  | .outside m => (bits S p 0).testBit m
  | .launch a m => 1≤a && a≤14 && (bits S p a).testBit m
  | .timeout => false

def entryCheck (high : Bool) (S : Sets) (p m i : Nat) : Bool :=
  let v := surface high i
  accepted S p (walk high 24 m v.1 v.2 (inward high))

def omittedCheck (high : Bool) (S : Sets) (p i : Nat) : Bool :=
  let j := i+1
  if Inside high ((j:Int)-1) j then true else sub (bits S p 0) (bits S p (2*j))

def basicCheck (high : Bool) (S : Sets) (p : Nat) : Bool :=
  span (omittedCheck high S p) 0 7 &&
  every (fun m => span (entryCheck high S p m) 0 3) 128 (bits S p 0)

def liftCheck (S : Sets) (u p : Nat) : Bool :=
  (slot u 0 == slot p 0) && span (fun i => sub (bits S u i) (bits S p i)) 1 14

variable {high : Bool} {S : Sets} {p u m a : Nat} {r : Reply}

theorem accepted_sound (h : accepted S p r=true) :
    Accepted (exterior S p) (frontier S p) r := by
  cases r with
  | wall => trivial
  | outside => exact h
  | launch a m =>
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  | timeout => contradiction

theorem basic_sound (h : basicCheck high S p=true) :
    Closed high (exterior S p) (frontier S p) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro m hm i hi
    have he := every_sound hb m hm
    exact ⟨24,accepted_sound (Range.of_span he i (by omega) (by omega))⟩
  · intro m hm j h1 h7 ho
    have he := Range.of_span ha (j-1) (by omega) (by omega)
    simp only [omittedCheck,show j-1+1=j by omega,ite_eq_right ho] at he
    exact ⟨by omega,by omega,sub_sound he hm⟩

theorem lift_frontier (h : liftCheck S u p=true)
    (h₀ : frontier S u a m) : frontier S p a m := by
  obtain ⟨_,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,ha',hm⟩ := h₀
  exact ⟨ha,ha',sub_sound (Range.of_span hc a ha (by omega)) hm⟩

theorem lift_exterior (h : liftCheck S u p=true) :
    exterior S u=exterior S p := by
  obtain ⟨he,_⟩ := Bool.and_eq_true_iff.mp h
  have eq : slot u 0=slot p 0 := eq_of_beq he
  funext x
  simp only [exterior,bits,eq]

theorem lift_accepted (h : liftCheck S u p=true)
    (hr : Accepted (exterior S u) (frontier S u) r) :
    Accepted (exterior S p) (frontier S p) r := by
  rw [lift_exterior h] at hr
  cases r with
  | wall => trivial
  | outside => exact hr
  | launch => exact lift_frontier h hr
  | timeout => exact hr

theorem lift_sound (h : liftCheck S u p=true)
    (C : Closed high (exterior S u) (frontier S u)) :
    Closed high (exterior S p) (frontier S p) := by
  constructor
  · intro m hm i hi
    rw [←lift_exterior h] at hm
    obtain ⟨k,hk⟩ := C.entry m hm i hi
    exact ⟨k,lift_accepted h hk⟩
  · intro m hm j h1 h7 ho
    rw [←lift_exterior h] at hm
    exact lift_frontier h (C.omitted m hm j h1 h7 ho)

end LangtonsAnt.Fourteen.Table
