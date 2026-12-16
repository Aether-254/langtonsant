import BasinChannelKeep

/-!
# Physical interpretation of every successful launch

A positive instruction length requires the current position in
the stepping room. Thus only the first western time can terminate
a verified launch by a new menu. Its selected exit height is checked
against the actual western pose. Collision and absent-endpoint
terminations instead give contradictions.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid
open Cone (base)

variable {s : State} {X y : Int} {q watch b : Bool} {mode : Mode} {root : Plan}
  {p : Point} {m u i t j k N : Nat} {d : Direction} {B : Board}

theorem stop.sound (e : Single s q X y) (ht : Tight s) (a : Active s q X y mode)
    (hs : stop q watch mode root b j m u p d=true)
    (hw : Walked s X i t) (h : Log s N X (base 9 q y) t p d B)
    (hb : Plane B m) (hu : Proven s X (base 9 q y) u) :
    Covers s q X (base 9 q y) N (Keep s X (base 9 q y) root) i b := by
  have hp : Seen s (X+p.1) (base 9 q y+p.2) := ⟨t,h.here⟩
  rw [stop] at hs
  split at hs
  · exact False.elim (collision.reject ht hu hp hs)
  split at hs
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hs
    have hz := hw.end_at h hs.1.1 hs.1.2
    have hl : level s (base 9 q y) t=p.2 := by rw [level,h.here];dsimp [vec];omega
    have he := hz.2.1.menu e.edge
    rw [hl] at he
    have hm := hs.2
    rw [ite_eq_left he,List.all_eq_true] at hm
    refine ⟨t,h.time,hz,?_⟩
    intro z c hc
    rw [hl] at hc
    refine ⟨m,warm watch u p,hm (z,c) hc,?_,hu.warm watch hp⟩
    exact fun r hr => (h.ink r).trans (hb r hr)
  split at hs
  · rename_i hf
    rw [hf.1,Int.add_zero] at hp
    have := e.edge.here _ hp
    omega
  exact False.elim (missing.reject e ht a hp hs)

theorem walk.sound (e : Single s q X y) (ht : Tight s) (a : Active s q X y mode)
    (he : X+12≤(run s N).pos.1) (hs : walk q watch mode root b j k m u p d=true)
    (hw : Walked s X i t) (h : Log s N X (base 9 q y) t p d B)
    (hb : Plane B m) (hu : Proven s X (base 9 q y) u) :
    Covers s q X (base 9 q y) N (Keep s X (base 9 q y) root) i b := by
  induction k generalizing m u p d t B with
  | zero => exact stop.sound e ht a hs hw h hb hu
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hp := hs.1
    have hc : B p=m.testBit (slot p) := by rw [hb p hp.1,ite_eq_left hp]
    exact ih hs.2 (hw.after h hp) (tick h he hp hc) (hb.change hp)
      (hu.fill hp.sheet ⟨t,h.here⟩)

end LangtonsAnt.Basin.Cape.Channel
