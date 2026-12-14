import TriPhysicalBase
import TriAll

/-!
# Exposed width fourteen: at most twelve completed returns

The strip prefix may have arbitrary length. Its alignment is
(B+1)%2=axisParity s, and the full half-plane from X−12 starts white.
The endpoint description is necessary, not a reachability assertion.
-/
namespace LangtonsAnt.ExposedColumn.Trio.Certified
open Duet.Certified (usage seen)
variable {X B : Int} {s : State} {N : Nat}

/-- A strictly west endpoint has one of 152 listed masks. The cost is
twelve precisely at the indicated two masks, if either is attained. -/
theorem endpoint (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X)
    (hend : (run s N).pos.1 < X) :
    let b := seen X B (run s N).board
    b ∈ trimmed ∧ returns X s N ≤ 12 ∧
    (returns X s N = 12 ↔ b=0x5220 ∨ b=0x5fa0) ∧
    arrivals X (B+4) s N + arrivals X (B+6) s N ≤ 2 ∧
    arrivals X (B+8) s N + arrivals X (B+10) s N ≤ 6 ∧
    (∀ h : Nat, h≤14 → h%2=0 →
      arrivals X (B+h) s N ≤ quota h ∧ usage b h = arrivals X (B+h) s N) :=
  endpoint_of_closed closed hx hw ha hs hedge hend

/-- At most twelve X→X−1 returns, without an endpoint restriction. -/
theorem capacity12 (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i≤N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hedge : ∀ i, i≤N → (run s i).pos.1 ≤ X) :
    returns X s N ≤ 12 :=
  capacity_of_closed closed hx hw ha hs hedge

/-- At the first crossing of X+1, there have been at most thirteen
entries into X, including the final transfer. -/
theorem record13 (hx : s.pos.1 < X-12)
    (hw : ∀ p : Point, X-12 ≤ p.1 → s.board p=false) (ha : (B+1)%2=axisParity s)
    (hs : ∀ i, i<N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14)
    (hr : (run s N).pos.1=X+1)
    (hfirst : ∀ i, i<N → (run s i).pos.1<X+1) :
    (entries X s N).length ≤ 13 :=
  record_of_closed closed hx hw ha hs hr hfirst

#print axioms endpoint
#print axioms capacity12
#print axioms record13
end LangtonsAnt.ExposedColumn.Trio.Certified
