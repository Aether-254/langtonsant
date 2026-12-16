import SignCrossBlock

/-!
# A bounded-gap test allowing one arbitrary exception

The exceptional site may depend on the cut. In the opposite direction
one fixed pair of sites works throughout each long bad block.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

def Remote (s : State) (R : Nat) (p : Point) := Used s p ∧ ¬Near s.pos p R

def Single (s : State) (R : Nat) := ∀ p q, Remote s R p → Remote s R q → p=q

def Frequent (s : State) :=
  ∃ R L T, ∀ n, T≤n → ∃ a, a≤L ∧ Single (run s (n+a)) R

def Thick (s : State) :=
  ∀ T R L, ∃ n x y, T≤n ∧ x≠y ∧ ∀ a, a≤L →
    Remote (run s (n+a)) R x ∧ Remote (run s (n+a)) R y

theorem Block.remote_pair (h : Block s i j k l n R L) (ha : a≤L) :
    Remote (run s (n+a)) R (run s i).pos ∧ Remote (run s (n+a)) R (run s k).pos :=
  ⟨⟨(h.pair ha).1.used,(h.remote _ ha).1⟩,⟨(h.pair ha).2.used,(h.remote _ ha).2⟩⟩

theorem thick (hs : Supply s) (hm : ¬Moves s) : Thick s := by
  intro T R L
  obtain ⟨i,j,k,l,n,hi,hb⟩ := cofinal hs hm T R L
  have hk := hb.order
  have hl := hb.left
  exact ⟨n,_,_,by omega,hb.sites,fun _ ha => hb.remote_pair ha⟩

theorem incompatible (h : Thick s) : ¬Frequent s := by
  rintro ⟨R,L,T,ht⟩
  obtain ⟨n,x,y,hn,hxy,hh⟩ := h T R L
  obtain ⟨a,ha,he⟩ := ht n hn
  exact hxy (he x y (hh _ ha).1 (hh _ ha).2)

theorem frequent (hs : Supply s) (hm : Moves s) : Frequent s := by
  obtain ⟨T,P,v,hp,_,hh⟩ := hm
  refine ⟨radius P v,0,T,?_⟩
  intro n hn
  refine ⟨0,Nat.le_refl _,?_⟩
  intro x y hx _
  exact (hx.2 (all_late hh hp hs (by omega) _ hx.1)).elim

theorem test (hs : Supply s) : Moves s ↔ Frequent s :=
  ⟨frequent hs,fun h => Classical.byContradiction fun hn => incompatible (thick hs hn) h⟩

theorem obstruction (hs : Supply s) : ¬Moves s ↔ Thick s :=
  ⟨thick hs,fun h hm => incompatible h (frequent hs hm)⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
