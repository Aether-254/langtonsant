import BasinChannelTicket

/-!
# Finite menus after a westward departure

The menu lists overapproximations, not claims that each listed
continuation is realizable. An empty menu at a second lower pulse
certifies a contradiction rather than permission to reset the bit.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid Cone

def options (q b : Bool) (w : Int) : List (Int × Bool) :=
  let normal := (initial q).map (fun h => (h,b))
  if q then normal ++ (if w=5 ∧ b=false then [(6,true)] else [])
  else if w=3 then (if b then [] else [(4,true)]) else normal

variable {s : State} {q b : Bool} {X y : Int} {t j : Nat}

theorem Trip.switch (h : Trip s X t j) (e : Single s q X y)
    (u : Bounce s q X y) (a : Status s q X y t b) :
    ∃ c, (level s (base 9 q y) j,c) ∈ options q b (level s (base 9 q y) t) ∧
      Status s q X y j c := by
  by_cases hs : Struck s q X y t j
  · obtain ⟨hb,hc⟩ := a.spent e hs
    obtain ⟨_,hw,he⟩ := h.pair u hs
    exact ⟨true,by rw [hw,he,hb];cases q <;> simp [options],hc⟩
  have hx : level s (base 9 q y) j ∈ initial q := by
    rcases h.back.menu e.edge with hh|⟨rfl,hh⟩
    · exact hh
    obtain ⟨hj,_,hp⟩ := h.upper u hh
    exact False.elim (hs ⟨j-1,by omega,by omega,hp⟩)
  refine ⟨b,?_,a.untouched (Nat.le_of_lt h.later) hs⟩
  have hi := List.mem_map_of_mem (f:=fun z => (z,b)) hx
  cases q
  · have ne : level s (base 9 false y) t≠3 := by
      intro hw
      obtain ⟨_,_,hp⟩ := h.lower u hw
      exact hs ⟨t,Nat.le_refl _,h.later,hp⟩
    simp only [options,Bool.false_eq_true,ite_false,ite_eq_right ne]
    exact hi
  simp only [options,ite_true]
  exact List.mem_append_left _ hi

theorem lower_lock (b : Bool) :
    options false b 3=(if b then [] else [(4,true)]) := by
  simp [options]

theorem upper_eligibility {w : Int} :
    (6,true) ∈ options true b w ↔ w=5 ∧ b=false := by
  simp only [options,ite_true]
  split <;> simp [initial] <;> grind

end LangtonsAnt.Basin.Cape.Channel
