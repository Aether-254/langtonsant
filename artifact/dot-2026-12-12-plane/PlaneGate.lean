import PlaneTrace

/-!
# Eight simultaneous event tests and the two oriented diagonal tests
-/
namespace LangtonsAnt.Pigment.Plane
open Jetty

def west (p : Point) := decide (p.1<0)
def east (p : Point) := decide (0<p.1)
def low (p : Point) := decide (p.2<0)
def high (p : Point) := decide (0<p.2)
def strict (x y : Int) := decide (x≤0 ∧ y≤0 ∧ x+y<0)
def sw (p : Point) := strict p.1 p.2
def nw (p : Point) := strict p.1 (-p.2)
def se (p : Point) := strict (-p.1) p.2
def ne (p : Point) := strict (-p.1) (-p.2)
def plus (p : Point) := decide (p.1+p.2<0)
def minus (p : Point) := decide (p.1-p.2<0)
def reverseSum (p : Point) := decide (0<p.1+p.2)

def verified (goal : Point → Bool) (n c : Nat) := go goal n 351 .east 0 0 c=true
def stays (goal : Point → Bool) (n : Nat) (ns : List Nat) := path goal n 351 .east (pack ns)=true

instance (goal : Point → Bool) (n c : Nat) : Decidable (verified goal n c) := by
  unfold verified
  infer_instance
instance (goal : Point → Bool) (n : Nat) (ns : List Nat) : Decidable (stays goal n ns) := by
  unfold stays
  infer_instance

end LangtonsAnt.Pigment.Plane
