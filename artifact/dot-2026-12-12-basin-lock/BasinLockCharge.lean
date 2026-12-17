import BasinMillReport

/-!
# The price of cutting a true run at the side of a slab

The side at X is broken only if X−1 and X are both occupied.
A run spanning both broken sides still incurs at most one
discount. Absence and occupancy concern the entire forward orbit.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

def seen (s : State) (q : Bool) (r X : Int) : Prop := At s q X (r-X)

noncomputable def edge (s : State) (q : Bool) (r X : Int) : Nat := by
  classical
  exact if seen s q r (X-1) ∧ seen s q r X then 1 else 0

theorem edge_le (s : State) (q : Bool) (r X : Int) : edge s q r X≤1 := by
  unfold edge;split <;> omega

theorem clear (h : ¬seen s q r A) : edge s q r A=0 ∧ edge s q r (A+1)=0 := by
  simp [edge,h]

theorem discount (a : Run s q A r m) (h : 1≤m) :
    ∃ d k : Nat, d≤1 ∧ d≤edge s q r A + edge s q r (A+m) ∧
      8*m≤k ∧ 9*m≤k+2*d ∧ 28*m≤3*k+3+5*d ∧
      Credit k (Fence s q A (A+m) r) := by
  by_cases g : ¬seen s q r (A-1) ∧ ¬seen s q r (A+m)
  · have u : Line s q A r m :=
      ⟨a.chain,g.1,g.2,a.rim.empty _ (by omega) (by omega),a.rim.empty _ (by omega) (by omega)⟩
    have hi := Mill.nine h
    have hc := Mill.charge h
    exact ⟨0,Mill.rate m,by omega,by omega,by omega,by omega,by omega,Mill.price u h⟩
  have b : 1≤edge s q r A + edge s q r (A+m) := by
    have x : seen s q r A := a.active _ (by omega) (by omega)
    have y : seen s q r (A+m-1) := a.active _ (by omega) (by omega)
    unfold edge
    split
    · omega
    next h0 =>
      split
      · omega
      next h1 => exact False.elim (g ⟨fun z => h0 ⟨z,x⟩, fun z => h1 ⟨y,z⟩⟩)
  have c := Dike.comparison h
  have t : 9*m ≤ Dike.tariff m + 2 := by unfold Dike.tariff Dike.peaks;omega
  exact ⟨1,Dike.tariff m,Nat.le_refl _,b,by omega,t,by omega,Dike.price a h⟩

end LangtonsAnt.Basin.Lock
