import BasinLeveePost

/-!
# If the opposite junction is fully occupied

Assume a peak receives a directed request and has at most
four visits. If it has two incidences at the other junction,
the first demand visit must read white. This conclusion is
not assumed for a one-sided boundary peak.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

def Load (s : State) (q : Bool) (x y : Int) (side : Bool) :=
  Pair (fun n => Touch s q (x+1) (y+1) n ∧ Via s q x y side n)

variable {s : State} {q side : Bool} {x y : Int} {i k j n m t : Nat}

theorem Claim.outside (d : Claim s q x y side t i k j)
    (v : ¬Via s q x y side n) : n≠i ∧ n≠k ∧ n≠j :=
  ⟨fun p => v (p.symm ▸ d.first_leg),fun p => v (p.symm ▸ d.next_leg),
    fun p => v (p.symm ▸ d.last_leg)⟩

theorem Claim.listed (d : Claim s q x y side t i k j) (h : ¬Five s q x y)
    (p : Touch s q (x+1) (y+1) n) (u : n≠i ∧ n≠k ∧ n≠j)
    (r : Touch s q (x+1) (y+1) m) : m=n ∨ m=i ∨ m=k ∨ m=j := by
  apply Classical.byContradiction
  intro z
  exact h (five d p r u (by omega) (by omega))

theorem Claim.before (d : Claim s q x y side t i k j) (a : Tip s q x y)
    (pair : Load s q x y (!side)) (h : ¬Five s q x y) : readColor s i=false := by
  cases dark : readColor s i
  · rfl
  have p : Pier.Hit s q (x+1) y i true := ⟨d.early,dark⟩
  obtain ⟨n,hn,e⟩ := p.fresh a.limits.2.clear
  have ne := e.diff p
  have l := d.less
  have b := d.more
  have ex : n≠i ∧ n≠k ∧ n≠j := by omega
  have only (z) (pz : Touch s q (x+1) (y+1) z) (oz : Via s q x y (!side) z) :
      z=k ∨ z=j := by
    rcases d.listed h e.here ex pz with eq|eq|eq|eq
    · subst z
      have r := lit a e.here oz e.color
      rw [Bool.not_not] at r
      have := d.least _ e.here r
      omega
    · subst z
      have f := both a d.early d.first_leg oz
      rw [dark] at f
      contradiction
    · exact .inl eq
    exact .inr eq
  obtain ⟨u,v,uv,⟨hu,yu⟩,⟨hv,yv⟩⟩ := pair
  have := only u hu yu
  have := only v hv yv
  have connected (z) (hz : z=k ∨ z=j) : Via s q x y (!side) z := by
    have alt : z=u ∨ z=v := by omega
    rcases alt with rfl|rfl <;> assumption
  have first : Pier.Hit s q (x+1) y k false :=
    ⟨d.middle,both a d.middle d.next_leg (connected _ (.inl rfl))⟩
  have last : Pier.Hit s q (x+1) y j false :=
    ⟨d.late,both a d.late d.last_leg (connected _ (.inr rfl))⟩
  obtain ⟨z,_,_,pz⟩ := first.between last b
  exact False.elim (h (five d e.here pz.here ex (by omega) (by omega)))

end LangtonsAnt.Basin.Levee
