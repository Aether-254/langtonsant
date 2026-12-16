import BasinCapeBreach

/-!
# The two distinct one-hit neighbors

The exceptional point of the preceding column, if occupied, is an
exposed low corner. The same is true of the neighboring diagonal
point one column farther west. These bounds count visits to the
actual points on the full trace, not local launches or prefixes.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

variable {s : State} {q : Bool} {x a X y : Int}

theorem Breach.west (h : Breach s q x a X y) (ht : Thin s 9)
    (z) (hz : At s q (X-1) z) : y+3≤z := by
  have := h.right
  have := h.charge ht (by omega) (by omega) hz
  omega

theorem Breach.advance (h : Breach s q x a X y) (ht : Thin s 9)
    (hp : At s q (X-1) (y+3)) : x<X-1 := by
  have := h.right
  exact h.extend ht (by omega) hp (b:=y) (by rw [show X-1+1=X by omega];exact h.low)
    (by omega) (by omega)

theorem Breach.next (h : Breach s q x a X y) (ht : Thin s 9)
    (hp : At s q (X-1) (y+3)) (z) (hz : At s q (X-2) z) : y+4≤z := by
  have := h.advance ht hp
  have := h.charge ht (by omega) (by omega) hz
  omega

theorem Breach.one (h : Breach s q x a X y) (ht : Thin s 9) :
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

theorem Breach.two (h : Breach s q x a X y) (ht : Thin s 9)
    (hp : At s q (X-1) (y+3)) : Once s q (X-2) (y+4) := by
  by_cases hu : At s q (X-2) (y+4)
  · have hs := h.side
    have := h.advance ht hp
    have hx := h.extend ht (by omega) hu (b:=y+3)
      (by rw [show X-2+1=X-1 by omega];exact hp) (by omega) (by omega)
    apply low_once
    · intro e;rw [e] at hs;dsimp at hs;omega
    · intro hv;have := h.next ht hp _ hv;omega
    · intro hv;have := h.charge ht (by omega) (by omega) hv;omega
  exact fun _ _ he _ => False.elim (hu ⟨_,he⟩)

theorem Breach.single (h : Breach s q x a X y) (ht : Thin s 9) : Single s q X y := by
  have := h.side
  have := h.right
  have hs : s.pos.1<X := by omega
  exact ⟨ht.edge (w:=9) hs (fun p hp => h.blank _ (by omega)) h.low h.least (h.west ht),h.low,
    flank hs h.low (fun hp => by have := h.west ht _ hp;omega),h.one ht⟩

end LangtonsAnt.Basin.Cape
