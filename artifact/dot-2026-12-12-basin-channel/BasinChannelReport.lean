import BasinChannelWalk

/-!
# The two finite launch conditions imply the ten-unit threshold

The one-bit transition rule, current ink, and trajectory masks are
connected to the original Rebound obligations here. Both signed
tables remain explicit hypotheses. No successful run of a generator
is assumed, nor does this file provide either witness.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid
open Cone (base)

variable {s : State} {q : Bool} {X y : Int} {mode : Mode} {N : Nat}

theorem Closed.reject (h : Closed q mode) (ht : Tight s) (e : Single s q X y)
    (u : Bounce s q X y) (a : Active s q X y mode) (he : X+12≤(run s N).pos.1) : False := by
  obtain ⟨watch,root,h₀,hv⟩ := h
  apply blockade e u (by omega : X≤(run s N).pos.1) (Keep s X (base 9 q y) root)
    (Keep.stable _ _ _ _) (Keep.init e ht a h₀)
  rintro i b hi hx _ ⟨m,v,hm,hb,hu⟩
  obtain ⟨j,k,hw⟩ := launch hv hm
  have hp : Seen s (X+(-1)) (base 9 q y+level s (base 9 q y) i) := by
    refine ⟨i-1,?_⟩
    rw [hx.came]
    apply Prod.ext <;> dsimp [level] <;> omega
  exact walk.sound e ht a he hw ⟨hx,Nat.le_refl _,by intro;omega⟩
    (Oct.arriving _ hi hx.here hx.dir) hb
    (hu.warm (p:=(-1,level s (base 9 q y) i)) watch hp)

theorem Checked.rebound (h : Checked q) : Rebound q := by
  intro s X y N ht e u he
  rcases h with h|⟨h₁,h₀⟩
  · exact h.reject ht e u True.intro he
  by_cases ha : At s q X (y+9)
  · exact h₁.reject ht e u ha he
  exact h₀.reject ht e u ha he

theorem threshold (low : Checked false) (high : Checked true) (k : Nat) :
    Universal k ↔ k≤10 :=
  rebound_threshold low.rebound high.rebound k

end LangtonsAnt.Basin.Cape.Channel
