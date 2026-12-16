import BasinStraitMenu

/-!
# A single exact spent bit, with profile-specific successors

In the vacant and remote profiles the exceptional point cannot
be visited. The extra row at the opposite endpoint changes the
ordinary menus, not the timing or eligibility of the bounce.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone
open Cape.Channel (Trip level Status Struck)

def options (q : Bool) (m : Shape) (b : Bool) (w : Int) : List (Int × Bool) :=
  let normal := (initial q m).map (fun h => (h,b))
  if q then normal ++ (if m=.single ∧ w=5 ∧ b=false then [(6,true)] else [])
  else if w=3 then (if m=.single ∧ b=false then [(4,true)] else []) else normal

variable {s : State} {q b : Bool} {m : Shape} {X y z : Int} {t j : Nat}

theorem Frame.spent (e : Frame s q X y m) (h : Status s q X y t b)
    (hu : Struck s q X y t j) : b=false ∧ Status s q X y j true := by
  obtain ⟨i,hi,hj,hp⟩ := hu
  refine ⟨?_,⟨fun _ => ⟨i,hj,hp⟩,fun _ => rfl⟩⟩
  cases b
  · rfl
  obtain ⟨n,hn,hp'⟩ := h.mp rfl
  have := e.trigger.single n i hp' hp
  omega

theorem Frame.switch (e : Frame s q X y m) (h : Trip s X t j) (a : Status s q X y t b) :
    ∃ c, (level s (base 9 q y) j,c) ∈ options q m b (level s (base 9 q y) t) ∧
      Status s q X y j c := by
  by_cases hs : Struck s q X y t j
  · obtain ⟨hb,hc⟩ := e.spent a hs
    obtain ⟨_,hw,he⟩ := h.pair e.bounce hs
    exact ⟨true,by rw [hw,he,hb,e.struck hs];cases q <;> simp [options],hc⟩
  have hx : level s (base 9 q y) j ∈ initial q m := by
    rcases e.entry h.back with hh|⟨rfl,_,hh⟩
    · exact hh
    obtain ⟨hj,_,hp⟩ := h.upper e.bounce hh
    exact False.elim (hs ⟨j-1,by omega,by omega,hp⟩)
  refine ⟨b,?_,a.untouched (Nat.le_of_lt h.later) hs⟩
  have hi := List.mem_map_of_mem (f:=fun z => (z,b)) hx
  cases q
  · have ne : level s (base 9 false y) t≠3 := by
      intro hw
      obtain ⟨_,_,hp⟩ := h.lower e.bounce hw
      exact hs ⟨t,Nat.le_refl _,h.later,hp⟩
    simp only [options,Bool.false_eq_true,ite_false,ite_eq_right ne]
    exact hi
  simp only [options,ite_true]
  exact List.mem_append_left _ hi

theorem lower_lock :
    options false m b 3=(if m=.single ∧ b=false then [(4,true)] else []) := by
  simp [options]

theorem upper_eligibility :
    (6,true) ∈ options true m b z ↔ m=.single ∧ z=5 ∧ b=false := by
  simp only [options,ite_true]
  split <;> simp [initial] <;> grind

end LangtonsAnt.Basin.Strait
