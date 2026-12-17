import BasinWeirReport

/-!
# Orientation of the earlier junction white

A request occurs at a junction with a white visit followed by
two black visits. For east-going requests the white links the
south low to the east peak; for west-going it links the west
low to the north peak. This white is in fact the first query
to the junction. We derive that fact rather than assume a time
bound on the visit sequence.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

structure Order (s : State) (q : Bool) (x y : Int) (i k j : Nat) : Prop where
  less : i<k
  more : k<j
  early : Pier.Hit s q x y i false
  middle : Pier.Hit s q x y k true
  late : Pier.Hit s q x y j true

def East (s : State) (q : Bool) (x y : Int) :=
  ∃ i k j, Order s q x y i k j ∧ South s q x y i ∧ Right s q x y i

def Westward (s : State) (q : Bool) (x y : Int) :=
  ∃ i k j, Order s q x y i k j ∧ North s q x y i ∧ West s q x y i

variable {s : State} {q : Bool} {x y : Int} {i k j n : Nat}

theorem Order.first (d : Order s q x y i k j) (h : Station s q x y)
    (p : Touch s q x (y+1) n) : i≤n := by
  obtain ⟨m,hm,hg,w⟩ := d.middle.between d.late d.more
  have l := d.less
  obtain ⟨_,u⟩ := h.matching d.early w (by omega)
  obtain ⟨t,ht,e⟩ := Pier.Hit.fresh (b:=readColor s n) ⟨p,rfl⟩ h.clear
  have := (u t).mp e
  omega

theorem directed (h : Station s q x y) : Tie s q x y ↔ East s q x y ∨ Westward s q x y := by
  constructor
  · rintro ⟨i,k,j,l,u,a,b,c⟩
    rcases h.white a with p|p
    · exact .inl ⟨_,_,_,⟨l,u,a,b,c⟩,p⟩
    exact .inr ⟨_,_,_,⟨l,u,a,b,c⟩,p⟩
  rintro (⟨_,_,_,d,_⟩|⟨_,_,_,d,_⟩) <;>
    exact ⟨_,_,_,d.less,d.more,d.early,d.middle,d.late⟩

theorem opposite (h : Station s q x y) (a : East s q x y)
    (b : Westward s q x y) : False := by
  obtain ⟨i,_,_,d,k,_⟩ := a
  obtain ⟨j,_,_,e,v,_⟩ := b
  have := d.first h e.early.here
  have := e.first h d.early.here
  rw [show j=i by omega] at v
  exact k.no_north v

theorem East.four (a : Tip s q x y) (d : East s q x y) : Heavy s q x y := by
  obtain ⟨_,_,_,u,v,w⟩ := d
  exact south_push a u.early u.middle u.late u.less u.more v w

theorem Westward.four (a : Tip s q x y) (d : Westward s q (x+1) (y-1)) : Heavy s q x y := by
  obtain ⟨_,_,_,u,v,w⟩ := d
  exact west_push a u.early u.middle u.late u.less u.more w v

end LangtonsAnt.Basin.Levee
