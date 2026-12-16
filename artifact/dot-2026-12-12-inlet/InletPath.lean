import InletReceipt

/-!
# The five-bit trigger reduces to one strictly earlier position

At east arrival time t, require a query of (−2,0) at some i with
i+4<t. A query at i=t−4 does not count: in that case the
intermediate southward step leaves the wrong color behind.
-/
namespace LangtonsAnt.Pigment.Inlet
open Bight (Rear)
set_option maxHeartbeats 740000
variable {s : State} {n t i : Nat}

theorem rising (s : State) (t : Nat) :
    weight (run s t).pos≤weight s.pos+t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←move_into s t]
    cases (run s (t+1)).dir <;> simp only [move,weight] at * <;> omega

theorem Arrival.late (e : Arrival s t) : 3≤t := by
  have a := rising s t
  rw [e.origin,show weight (0,0)=0 by rfl] at a
  have w := e.start
  omega

theorem Arrival.early (e : Arrival s (n+3))
    (u : Rear (run s (n+3)).board) : ∃ i, i+1<n ∧ (run s i).pos=(-2,0) := by
  obtain ⟨⟨i,l,p⟩,h⟩ := e.receipt.mp u
  refine ⟨i,?_,p⟩
  have a := e.back_three.1
  have x : i≠n := by
    intro v
    rw [v,a] at p
    contradiction
  have y : i+1≠n := by
    intro v
    have z := move_into s i
    rw [p,v,h,a] at z
    contradiction
  omega

theorem Arrival.north_of_early (e : Arrival s (n+3))
    (l : i+1<n) (p : (run s i).pos=(-2,0)) : (run s n).dir=.north := by
  cases n with
  | zero => omega
  | succ n =>
    rcases e.back_three.2 with h|h
    · exact h
    have y := move_into s n
    rw [h,e.back_three.1] at y
    have a : (run s n).pos=(-2,0) := by
      simp only [move,Prod.mk.injEq] at y
      apply Prod.ext <;> simp only <;> omega
    have b := (e.ink (m:=n) (p:=(-2,0)) (by omega) (by decide)).mpr ⟨i,by omega,p⟩
    have v := e.two (i:=n) (by omega) (by rw [a];rfl)
    unfold readColor at v
    rw [a,b] at v
    contradiction

theorem Arrival.path (e : Arrival s t) :
    Rear (run s t).board ↔ ∃ i, i+4<t ∧ (run s i).pos=(-2,0) := by
  obtain ⟨n,q⟩ := Nat.le.dest e.late
  rw [Nat.add_comm] at q
  subst t
  constructor
  · intro v
    obtain ⟨i,l,p⟩ := e.early v
    exact ⟨i,by omega,p⟩
  rintro ⟨i,l,p⟩
  exact e.receipt.mpr ⟨⟨i,by omega,p⟩,e.north_of_early (by omega) p⟩

#print axioms rising
#print axioms Arrival.late
#print axioms Arrival.early
#print axioms Arrival.north_of_early
#print axioms Arrival.path
end LangtonsAnt.Pigment.Inlet
