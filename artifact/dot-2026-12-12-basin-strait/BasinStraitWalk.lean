import BasinStraitKeep

/-!
# A verified launch respects the real trajectory

Every terminal contradiction is separately checked. A west exit
must be the actual first return and passes the unchanged eastern
ink and accumulated evidence to every permissible continuation.
-/
namespace LangtonsAnt.Basin.Strait
open Grid
open Cone (base)
open Cape.Channel (Plan Walked Plane Proven level warm tick)

variable {s : State} {X y : Int} {q watch b : Bool} {mode : Shape} {root : Plan}
  {p : Point} {m u i t j k N : Nat} {d : Direction} {B : Board}

theorem stop.sound (e : Frame s q X y mode)
    (hs : stop q watch mode root b j m u p d=true)
    (hw : Walked s X i t) (h : Log s N X (base 9 q y) t p d B)
    (hb : Plane B m) (hu : Proven s X (base 9 q y) u) :
    Covers s q mode X (base 9 q y) N (Keep s X (base 9 q y) root) i b := by
  have hp : Seen s (X+p.1) (base 9 q y+p.2) := ⟨t,h.here⟩
  rw [stop] at hs
  split at hs
  · exact False.elim (collision.reject e.cap hu hp hs)
  split at hs
  · obtain ⟨z,hz,hu'⟩ := List.any_eq_true.mp hs
    exact False.elim (far_reject e.cap (e.extra hz) hp hu')
  split at hs
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hs
    exact False.elim (e.ink h hb hs.1 hs.2)
  split at hs
  · rw [Bool.and_eq_true,decide_eq_true_eq] at hs
    have hz := hw.end_at h hs.1.1 hs.1.2
    have hl : level s (base 9 q y) t=p.2 := by rw [level,h.here];dsimp [vec];omega
    have he := e.exit hz.2.1
    rw [hl] at he
    have hm := hs.2
    rw [ite_eq_left he,List.all_eq_true] at hm
    refine ⟨t,h.time,hz,?_⟩
    intro z c hc
    rw [hl] at hc
    refine ⟨m,warm watch u p,hm (z,c) hc,?_,hu.warm watch hp⟩
    exact fun r hr => (h.ink r).trans (hb r hr)
  exact False.elim (e.outside hp (of_decide_eq_true hs))

theorem walk.sound (e : Frame s q X y mode)
    (he : X+12≤(run s N).pos.1) (hs : walk q watch mode root b j k m u p d=true)
    (hw : Walked s X i t) (h : Log s N X (base 9 q y) t p d B)
    (hb : Plane B m) (hu : Proven s X (base 9 q y) u) :
    Covers s q mode X (base 9 q y) N (Keep s X (base 9 q y) root) i b := by
  induction k generalizing m u p d t B with
  | zero => exact stop.sound e hs hw h hb hu
  | succ k ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hp := hs.1
    have hc : B p=m.testBit (Cape.Channel.slot p) := by rw [hb p hp.1,ite_eq_left hp]
    exact ih hs.2 (hw.after h hp) (tick h he hp hc) (hb.change hp)
      (hu.fill hp.sheet ⟨t,h.here⟩)

end LangtonsAnt.Basin.Strait
