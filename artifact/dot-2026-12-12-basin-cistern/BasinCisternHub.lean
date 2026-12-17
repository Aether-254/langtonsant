import BasinCisternPath

/-!
# The two queries on the hub cannot both be white

Intervening visits are not assumed absent. Two white reads of the very same
point would force an intervening black read there. The only black reads are
at three other points of the square. At least one of the two hub turns thus
revisits an outer peak, two ticks outside the forced word.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

variable {s : State} {q : Bool} {x y r z w : Int} {i j n t : Nat}

theorem bridge (p : Pattern s (t+2)) :
    (run s t).pos=(run s (t+12)).pos ∨ (run s (t+14)).pos=(run s (t+2)).pos := by
  have b := frame p
  cases a : readColor s (t+1)
  · cases c : readColor s (t+13)
    · let x := (run s (t+1)).pos.1
      let y := (run s (t+1)).pos.2-1
      have g : Touch s false x (y+1) (t+1) := by simp [Touch,x,y,sign]
      have l : Pier.Hit s false x y (t+1) false := ⟨g,a⟩
      have r' : Pier.Hit s false x y (t+13) false := ⟨b.hub.trans g,c⟩
      obtain ⟨j,m,n,h⟩ := l.between r' (by omega)
      have here := h.here.trans g.symm
      have col : readColor s j=true := h.color
      obtain ⟨i,rfl⟩ : ∃ i, j=t+2+i := ⟨j-(t+2),by omega⟩
      rw [Dock.decode p i (by omega)] at col
      have black_at : i=0 ∨ i=5 ∨ i=10 := of_decide_eq_true col
      rcases black_at with rfl|rfl|rfl
      · exact False.elim (b.first here)
      · exact False.elim (b.gate here)
      · exact False.elim (b.last here)
    exact .inr (b.after c)
  exact .inl (b.before a)

end LangtonsAnt.Basin.Cistern
