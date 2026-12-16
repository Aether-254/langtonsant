import BasinPierRoute

/-!
# Matching junction whites to the two exposed low sites

No assumption of finite support, repetition, or connected
occupancy occurs here. Exposure excludes just the three
rank-one-lower points shared by the two low sites.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

structure Exposed (s : State) (q : Bool) (x y : Int) : Prop where
  side : s.pos.1<x-1
  clear : Clear s (x-1)
  below : ¬At s q x (y-1)
  middle : ¬At s q (x-1) y
  left : ¬At s q (x-2) (y+1)

variable {s : State} {q : Bool} {x y : Int} {i j : Nat}

theorem Station.unique_south (h : Station s q x y)
    (a : Hit s q x y i false) (b : Hit s q x y j false)
    (u : South s q x y i) (v : South s q x y j) : i=j := by
  have e : arm q i=arm q j := h.low _ _ u v
  have := a.here.pos h.side
  have := b.here.pos h.side
  cases q <;> simp [arm] at e <;> omega

theorem Station.unique_west (h : Station s q x y)
    (a : Hit s q x y i false) (b : Hit s q x y j false)
    (u : West s q x y i) (v : West s q x y j) : i=j := by
  have e : leg q i=leg q j := h.west _ _ u v
  have := a.here.pos h.side
  have := b.here.pos h.side
  cases q <;> simp [leg] at e <;> omega

theorem shift : Mark s q (x-1) (y+1) ↔ Mark s q x y := by
  cases q <;> simp [Mark,sign] <;> omega

theorem Exposed.station (e : Exposed s q x y) (hm : Mark s q x y) : Station s q x y := by
  have := e.side
  refine ⟨by omega,fun p hp => e.clear _ (by omega),hm,low_once ?_ e.below e.middle,
    low_once ?_ ?_ ?_⟩
  · intro hu;rw [hu] at this;dsimp at this;omega
  · intro hu;rw [hu] at this;dsimp at this;omega
  · rw [show y+1-1=y by omega];exact e.middle
  rw [show x-1-1=x-2 by omega];exact e.left

theorem Exposed.south (e : Exposed s q x y) (hp : At s q x y) :
    Station s q x y ∧ ∃ i, Hit s q x y i false ∧ South s q x y i := by
  have hs : s.pos.1<x := by have := e.side;omega
  have hc : Clear s x := fun p hh => e.clear _ (by omega)
  have h := e.station (marked hp hs hc (.inl ⟨e.below,e.middle⟩))
  obtain ⟨i,hi⟩ := hp
  have hi' := Touch.pos hi hs
  have hl : Touch s q x (y+1) (leg q i) := (legs hi' hi h.mark e.below e.middle).2
  have hx : South s q x y (leg q i) := by
    unfold South
    rw [show arm q (leg q i)=i by cases q <;> simp [arm,leg] <;> omega]
    exact hi
  exact ⟨h,_,⟨hl,(h.ports hl).1.mpr (.inl hx)⟩,hx⟩

theorem Exposed.west (e : Exposed s q x y) (hp : At s q (x-1) (y+1)) :
    Station s q x y ∧ ∃ i, Hit s q x y i false ∧ West s q x y i := by
  have hb : ¬At s q (x-1) (y+1-1) := by rw [show y+1-1=y by omega];exact e.middle
  have hw : ¬At s q (x-1-1) (y+1) := by rw [show x-1-1=x-2 by omega];exact e.left
  have hm := marked hp e.side e.clear (.inl ⟨hb,hw⟩)
  have h := e.station (shift.mp hm)
  obtain ⟨i,hi⟩ := hp
  have hi' := Touch.pos hi e.side
  have hl := (legs hi' hi hm hb hw).1
  rw [show x-1+1=x by omega] at hl
  have hx : West s q x y (arm q i) := by
    unfold West
    rw [show leg q (arm q i)=i by cases q <;> simp [arm,leg] <;> omega]
    exact hi
  exact ⟨h,_,⟨hl,(h.ports hl).1.mpr (.inr hx)⟩,hx⟩

theorem Exposed.low_iff (e : Exposed s q x y) :
    (At s q x y ↔ ∃ i, Hit s q x y i false ∧ South s q x y i) ∧
    (At s q (x-1) (y+1) ↔ ∃ i, Hit s q x y i false ∧ West s q x y i) :=
  ⟨⟨fun a => (e.south a).2,fun ⟨_,_,u⟩ => ⟨_,u⟩⟩,
   ⟨fun a => (e.west a).2,fun ⟨_,_,u⟩ => ⟨_,u⟩⟩⟩

theorem Exposed.interior (e : Exposed s q x y) (hm : Mark s q x y) :
    At s q x (y+1) ↔ At s q x y ∨ At s q (x-1) (y+1) := by
  constructor
  · rintro ⟨i,hi⟩
    have h := e.station hm
    obtain ⟨_,_,u⟩ := Hit.fresh (b:=readColor s i) ⟨hi,rfl⟩ h.clear
    exact ((h.ports u.here).1.mp u.color).imp (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)
  rintro (a|a)
  · obtain ⟨i,hi,_⟩ := (e.south a).2
    exact ⟨i,hi.here⟩
  obtain ⟨i,hi,_⟩ := (e.west a).2
  exact ⟨i,hi.here⟩

end LangtonsAnt.Basin.Pier
