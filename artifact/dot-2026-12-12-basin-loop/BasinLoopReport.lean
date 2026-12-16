import BasinLoopLower
import BasinLoopEarlier

/-!
# Consequences for both signed edge configurations

The seven- and eight-step paths are proved separately. In particular
no sign symmetry of the turn rule is used. All contacts here refer
to the full trajectory, not a guessed prefix ending at a fixed cut.
-/
namespace LangtonsAnt.Basin.Loop
open Grid Cape

variable {s : State} {q : Bool} {X y : Int}

theorem lower_high (e : Single s false X y) (h : Tight s) (hu : At s false X (y+9)) :
    ∃ k, Lower s X y k := lower e (below e h hu)

theorem upper_high (e : Single s true X y) (h : Tight s) (hu : At s true X (y+9)) :
    ∃ k, Upper s X y k ∧ ∃ j, j<k ∧ Pose s j (X+2) (-(y+1)) := by
  have hl := below e h hu
  obtain ⟨k,hk⟩ := upper e hl
  exact ⟨_,hk,hk.earlier e hl⟩

theorem outer (e : Single s q X y) (hl : ¬At s q (X+1) (y-1)) :
    At s q (X+2) (y+1) ∧ (q=false → At s q (X+2) y) := by
  cases q
  · obtain ⟨k,hk⟩ := lower e hl
    exact ⟨⟨_,hk.outer⟩,fun _ => ⟨_,hk.exit⟩⟩
  obtain ⟨k,hk⟩ := upper e hl
  obtain ⟨j,_,hj⟩ := hk.earlier e hl
  exact ⟨⟨j,hj⟩,fun h => by contradiction⟩

theorem high (e : Single s q X y) (h : Tight s) (hu : At s q X (y+9)) :
    At s q (X+2) (y+1) ∧ (q=false → At s q (X+2) y) := outer e (below e h hu)

theorem third (e : Single s q X y) :
    (At s q (X+1) (y-1) ∧ At s q (X+2) (y-1)) ∨
      (At s q (X+2) (y+1) ∧ (q=false → At s q (X+2) y)) := by
  by_cases hh : At s q (X+1) (y-1)
  · left
    refine ⟨hh,?_⟩
    have := e.edge.side
    rw [show X+2=X+1+1 by omega]
    apply Cape.flank (by omega) hh
    rw [show X+1-1=X by omega]
    exact fun h => by have := e.interval h;omega
  exact .inr (outer e hh)

end LangtonsAnt.Basin.Loop
