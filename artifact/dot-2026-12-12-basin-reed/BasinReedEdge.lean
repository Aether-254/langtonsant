import BasinReedBreach

/-!
# The local trigger for an axial cap up to eleven

Both exceptional western corners, should they occur, have only
one visit. The launch interval itself now has the variable width
w, rather than nine as in Cape.Single.
-/
namespace LangtonsAnt.Basin.Reed
open Grid Cone
open Cape (Once low_once flank)

structure Trigger (s : State) (w : Nat) (q : Bool) (X y : Int) : Prop where
  edge : Edge s w q X (base w q y)
  low : At s q X y
  flank : At s q (X+1) y
  single : Once s q (X-1) (y+3)

variable {s : State} {q : Bool} {x a X y : Int}

theorem Breach.west (h : Breach s q x a X y) (ht : Thin s 11)
    (z) (hz : At s q (X-1) z) : y+3≤z := by
  have := h.right
  have := h.charge ht (by omega) (by omega) hz
  omega

theorem Breach.advance (h : Breach s q x a X y) (ht : Thin s 11)
    (hp : At s q (X-1) (y+3)) : x<X-1 := by
  have := h.right
  exact h.extend ht (by omega) hp (by omega)

theorem Breach.next (h : Breach s q x a X y) (ht : Thin s 11)
    (hp : At s q (X-1) (y+3)) (z) (hz : At s q (X-2) z) : y+4≤z := by
  have := h.advance ht hp
  have := h.charge ht (by omega) (by omega) hz
  omega

theorem Breach.one (h : Breach s q x a X y) (ht : Thin s 11) :
    Once s q (X-1) (y+3) := by
  by_cases hp : At s q (X-1) (y+3)
  · have hs := h.side
    have := h.advance ht hp
    apply low_once
    · intro e;rw [e] at hs;dsimp at hs;omega
    · intro hu;have := h.west ht _ hu;omega
    · rw [show X-1-1=X-2 by omega]
      intro hu;have := h.next ht hp _ hu;omega
  exact fun _ _ he _ => False.elim (hp ⟨_,he⟩)

theorem Breach.two (h : Breach s q x a X y) (ht : Thin s 11)
    (hp : At s q (X-1) (y+3)) : Once s q (X-2) (y+4) := by
  by_cases hu : At s q (X-2) (y+4)
  · have hs := h.side
    have := h.advance ht hp
    have hx := h.extend ht (by omega) hu (by omega)
    apply low_once
    · intro e;rw [e] at hs;dsimp at hs;omega
    · intro hv;have := h.next ht hp _ hv;omega
    · intro hv;have := h.charge ht (by omega) (by omega) hv;omega
  exact fun _ _ he _ => False.elim (hu ⟨_,he⟩)

theorem Breach.trigger {w : Nat} (h : Breach s q x a X y) (ht : Cap s w)
    (hw : w≤11) : Trigger s w q X y := by
  have h₀ := ht.relax hw
  have := h.side
  have := h.right
  have hs : s.pos.1<X := by omega
  exact ⟨ht.thin.edge (w:=w) hs (fun p hp => h.blank _ (by omega)) h.low h.least (h.west h₀),
    h.low,flank hs h.low (fun hp => by have := h.west h₀ _ hp;omega),h.one h₀⟩

end LangtonsAnt.Basin.Reed
