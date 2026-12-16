import BasinBuoyOrbit

/-!
# The two white neighbors of one exposed low

Both adjacent junctions are fresh and have the two single-use
low ports. Their visits on this low's legs are white. The third
point of the returning square is the northeast high site.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Cone Cape Pier

structure Tip (s : State) (q : Bool) (x y : Int) : Prop where
  up : Exposed s q x y
  east : Exposed s q (x+1) (y-1)
  low : At s q x y

structure Turn (s : State) (q : Bool) (x y : Int) (i : Nat) : Prop where
  time : 2≤i
  low : Touch s q x y i
  mid : readColor s i=false
  up : Pier.Hit s q x y (leg q i) false
  east : Pier.Hit s q (x+1) (y-1) (arm q i) false
  corner : Touch s q (x+1) (y+1) (i-2)

variable {s : State} {q : Bool} {x y : Int} {i : Nat}

theorem Tip.limits (e : Tip s q x y) : Station s q x y ∧ Station s q (x+1) (y-1) := by
  refine ⟨(e.up.south e.low).1,(e.east.west ?_).1⟩
  rw [show x+1-1=x by omega,show y-1+1=y by omega]
  exact e.low

theorem Tip.turn (e : Tip s q x y) (p : Touch s q x y i) : Turn s q x y i := by
  obtain ⟨u,v⟩ := e.limits
  have hi := p.pos u.side
  obtain ⟨_,_,hp,hw⟩ := first e.low u.side u.clear
  have white : readColor s i=false := by rw [u.low _ _ p hp];exact hw
  obtain ⟨r,h⟩ := legs hi p u.mark e.up.below e.up.middle
  have hu : Touch s q x (y+1) (leg q i) := h
  have hv : Touch s q (x+1) (y-1+1) (arm q i) := by
    rw [show y-1+1=y by omega];exact r
  have su : South s q x y (leg q i) := by
    unfold South
    rw [show arm q (leg q i)=i by cases q <;> simp [arm,leg] <;> omega]
    exact p
  have sv : West s q (x+1) (y-1) (arm q i) := by
    unfold West
    rw [show x+1-1=x by omega,show y-1+1=y by omega,
      show leg q (arm q i)=i by cases q <;> simp [leg,arm] <;> omega]
    exact p
  have up : Pier.Hit s q x y (leg q i) false := ⟨hu,(u.ports hu).1.mpr (.inl su)⟩
  have east : Pier.Hit s q (x+1) (y-1) (arm q i) false := ⟨hv,(v.ports hv).1.mpr (.inr sv)⟩
  have h₁ := hu.pos u.side
  have h₂ := hv.pos v.side
  refine ⟨by cases q <;> simp [arm,leg] at h₁ h₂ <;> omega,p,white,up,east,?_⟩
  cases q
  · rcases v.white east with ⟨_,hr⟩|⟨hr,_⟩
    · exact False.elim (sv.no_right hr)
    unfold North at hr
    rw [show y-1+2=y+1 by omega,show arm false (arm false i)=i-2 by simp [arm];omega] at hr
    exact hr
  rcases u.white up with ⟨_,hr⟩|⟨hr,_⟩
  · unfold Right at hr
    rw [show leg true (leg true i)=i-2 by simp [leg];omega] at hr
    exact hr
  exact False.elim (su.no_north hr)

end LangtonsAnt.Basin.Buoy
