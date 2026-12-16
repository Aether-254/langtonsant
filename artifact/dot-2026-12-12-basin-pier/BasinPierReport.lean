import BasinPierEnds

/-!
# Exposed rank contacts in a finite breach or along a western wall

Rank X+y+2 is the first allowable western rank in the fresh part
of a thirteen-slack breach. The extra west step needed by the
junction follows from the leftmost assumed low hit and the cap.
For a full western wall, only the start and white margin have to
be supplied. None of these results provides a forbidden-width law.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape Inlet

variable {s : State} {q : Bool} {x a X y t z : Int}

theorem wall (w : Wall s q X y) (hs : s.pos.1<t-1) (hc : Clear s (t-1))
    (ht : t<X) (hr : t+z=X+y+2) : Exposed s q t z := by
  exact ⟨hs,hc,fun u => by have := w ht u;omega,
    fun u => by have := w (by omega) u;omega,fun u => by have := w (by omega) u;omega⟩

theorem wall_three (w : Wall s q X y) (hs : s.pos.1<t-2) (hc : Clear s (t-2))
    (ht : t<X) (hr : t+z=X+y+2)
    (u : At s q t z) (v : At s q (t-1) (z+1)) (r : At s q (t-2) (z+2)) :
    Thrice s q t (z+2) := by
  apply triple (wall w (by omega) (fun p hh => hc _ (by omega)) ht hr) _ u v r
  exact wall w (by omega) (fun p hh => hc _ (by omega)) (by omega) (by omega)

theorem exposed (b : Reed.Breach s q x a X y) (h : Thin s 11)
    (hl : x≤t-2) (ht : t<X) (hr : t+z=X+y+2) : Exposed s q t z := by
  have := b.side
  refine ⟨by omega,fun p hp => b.blank _ (by omega),?_,?_,?_⟩ <;>
    intro u <;> have := b.charge h (by omega) (by omega) u <;> omega

theorem breach_two (b : Reed.Breach s q x a X y) (h : Thin s 11)
    (hl : x≤t-1) (ht : t<X) (hr : t+z=X+y+2)
    (u : At s q t z) (v : At s q (t-1) (z+1)) :
    x<t-1 ∧ (∃ i k j, Film s q t z i k j) ∧ Thrice s q t (z+1) ∧
      Twice s q t (z+2) ∧ Twice s q (t+1) (z+1) := by
  have he := b.extend h hl v (by omega)
  have e := exposed b h (by omega) ht hr
  exact ⟨he,e.paired.mp ⟨u,v⟩,e.two u v⟩

theorem breach_three (b : Reed.Breach s q x a X y) (h : Thin s 11)
    (hl : x≤t-2) (ht : t<X) (hr : t+z=X+y+2)
    (u : At s q t z) (v : At s q (t-1) (z+1)) (r : At s q (t-2) (z+2)) :
    x<t-2 ∧ Thrice s q t (z+2) := by
  have he := b.extend h hl r (by omega)
  exact ⟨he,triple (exposed b h hl ht hr)
    (exposed b h (by omega) (by omega) (by omega)) u v r⟩

end LangtonsAnt.Basin.Pier
