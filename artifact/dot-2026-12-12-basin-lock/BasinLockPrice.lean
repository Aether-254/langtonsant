import BasinLockSplit

/-!
# From complete wall accounting to an arbitrary sample of contacts

The debits belong only to the actual two slab sides. The listed
contacts may omit any number of queried lows between the sides.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

def count (W N D : Nat) : Nat :=
  max (8*N) (max (9*N-2*D) ((31*N+2-3*(W+1)-5*D)/3))

theorem floor (W N D : Nat) :
    8*N≤count W N D ∧ 9*N≤count W N D+2*D ∧
    31*N≤3*count W N D+3*(W+1)+5*D := by
  unfold count;omega

theorem contacts (w : Rim s q A B r) :
    ∃ hits starts : List Int, ∃ k : Nat, Roster (seen s q r) A B hits ∧ starts.Nodup ∧
      (∀ t, t∈starts ↔ t∈hits ∧ t-1∉hits) ∧
      hits.length+starts.length≤(B-A).toNat+1 ∧
      8*hits.length≤k ∧
      9*hits.length≤k+2*min starts.length (edge s q r A + edge s q r B) ∧
      28*hits.length≤3*k+3*starts.length+5*min starts.length (edge s q r A + edge s q r B) ∧
      Credit k (Fence s q A B r) := by
  obtain ⟨hits,starts,d,k,p,t,c,h,g,e,f,v,u⟩ := slab w
  have hi (x : Int) : x∈hits ↔ inside s q A B r x :=
    ⟨fun l => ((p.2 x).mp l).2.2,fun l => (p.2 x).mpr ⟨l.1,l.2.1,l⟩⟩
  refine ⟨hits,starts,k,⟨p.1,hi⟩,t.1,?_,by omega,e,by omega,by omega,u⟩
  intro x
  rw [t.2,hi,hi]
  exact ⟨fun z => z.2.2,fun z => ⟨z.1.1,z.1.2.1,z⟩⟩

theorem charge {l : List Int} (w : Rim s q A B r) (a : Listed s q A B r l)
    {D : Nat} (d : edge s q r A + edge s q r B ≤ D) :
    Credit (count (B-A).toNat l.length D) (Fence s q A B r) := by
  obtain ⟨hits,_,k,p,_,_,c,e,f,v,u⟩ := contacts w
  have sub : l ⊆ hits := fun i h => (p.2 i).mpr (a.2 i h)
  have z := a.1.length_le_of_subset sub
  exact Cove.cut u (by unfold count;omega)

theorem twoSides (s : State) (q : Bool) (A B r : Int) :
    edge s q r A + edge s q r B ≤ 2 :=
  Nat.add_le_add (edge_le _ _ _ _) (edge_le _ _ _ _)

theorem sampled {l : List Int} (w : Rim s q A B r) (a : Listed s q A B r l) :
    Credit (count (B-A).toNat l.length 2) (Fence s q A B r) :=
  charge w a (twoSides _ _ _ _ _)

end LangtonsAnt.Basin.Lock
