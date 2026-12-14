import WideOddTransit
import WideRelabel

namespace LangtonsAnt.RankPorts
open Packed

def visitOK (d x y : Nat) : Bool :=
  d == 0 || odd d || decide (4≤x+y)

theorem WideWord.placed_visitOK (w : WideWord) {f s : Bool} {d : Nat}
    {a b : Lane} {fr : Frontier} {ts : List Int}
    (hd : d<w.span)
    (hf : Models fr (w.face f s d))
    (hm : Placed ts (two a b) (w.view f s d)) :
    visitOK d a.length b.length=true := by
  unfold visitOK
  by_cases hz : d=0
  · simp [hz]
  by_cases ho : d%2=1
  · simp [odd,ho]
  have hh := w.cross_four s (by omega : 0<d) hd (by omega)
  have hfc : Models fr (ports true (w.view f s d)) := by rw [←w.face_eq]; exact hf
  have hlen := hm.size_flow hfc
  rw [w.view_flow] at hlen
  obtain ⟨_,ht⟩ := hf
  have hf' (b : Bool) : (fr true b).length=(w.face f s d true b).length := by
    simpa using congrArg List.length (ht true b).exacts
  have hflow : flow fr true=flow (w.face f s d) true := by
    unfold flow
    rw [hf',hf']
  have he : flow (w.face f s d) true=w.cross s (d-1) := by
    rw [WideWord.face,WideRelabel.flow_rel]
    simpa only [Nat.sub_add_cancel (show 1≤d by omega)] using w.front_flow s (d-1) true
  change a.length+b.length=flow fr true+w.cross s d at hlen
  rw [hflow,he] at hlen
  simp [show 4≤a.length+b.length by omega]

#print axioms WideWord.placed_visitOK
end LangtonsAnt.RankPorts
