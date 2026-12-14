import OuterTip
import NotchLargeResidue

/-!
## Four upper marks on a thin flank

The upper east tip is quarter-turned, the upper west tip half-turned.
In the local southeast coordinates, the extra restored margin lies
above the seven-by-seven square in one orientation and to its left in
the other. No reflection of the turning rule is used.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner
open Caps (alongX)

def aim (b : Bool) : Direction := if b then .south else .east
def offset (b : Bool) (X Y : Int) : Point := if b then (-X,Y) else (-Y,X)
def project (b : Bool) (X Y : Int) (p : Point) := place (aim b) (offset b X Y) p
def recover (b : Bool) (X Y : Int) (p : Point) := Notch.localPoint (aim b) (offset b X Y) p

structure Wing (s : State) (n R : Nat) (b : Bool) (X Y : Int) : Prop where
  start : Small R s.pos
  stop : Small R (run s n).pos
  fresh : ∀ z, s.board z = true → Small R z
  far : (R : Int)+88 ≤ X
  high : -(R : Int)-80 ≤ Y
  witness : ∃ p, (run s n).board p = true ∧ (R : Int) < alongX b p ∧ p.2 = Y
  rim : ∀ p, (run s n).board p = true → (R : Int) < alongX b p →
    X-6 ≤ alongX b p ∧ alongX b p ≤ X ∧ p.2 ≤ Y

private theorem undo (b : Bool) (X Y : Int) (p : Point) :
    recover b X Y (project b X Y p) = p :=
  Notch.localPoint_place _ _ _

private theorem redo (b : Bool) (X Y : Int) (p : Point) :
    project b X Y (recover b X Y p) = p :=
  Notch.place_localPoint _ _ _

namespace Wing

variable {s : State} {n R : Nat} {b : Bool} {X Y : Int} (h : Wing s n R b X Y)
include h

private theorem external (p : Point) (hp : scope b (project b X Y p)) :
    (R : Int) < alongX b p := by
  have := h.far
  cases b <;> simp [scope,spanX,spanY,project,place,aim,offset,addPoint,rotatePoint,alongX] at hp ⊢ <;>
    omega

private theorem off (p : Point) (hp : Small R p) : ¬ scope b (project b X Y p) := by
  intro he
  have := h.external _ he
  cases b <;> simp [alongX,Small] at hp this <;> omega

private theorem near (p : Point) (hp : scope b (project b X Y p)) (hb : (run s n).board p = true) :
    small (project b X Y p) ∧ -(R : Int)-86 ≤ p.2 := by
  have hh := h.rim p hb (h.external _ hp)
  have := h.high
  cases b <;> simp [scope,spanX,spanY,small,project,place,aim,offset,addPoint,rotatePoint,alongX]
    at hp hh ⊢ <;> omega

private theorem tip :
    ∃ z, scope b (project b X Y z) ∧ atTip b (project b X Y z) ∧ (run s n).board z = true := by
  obtain ⟨z,hb,hx,hy⟩ := h.witness
  have hh := h.rim z hb hx
  refine ⟨z,?_,?_,hb⟩ <;>
    cases b <;> simp [scope,spanX,spanY,atTip,project,place,aim,offset,addPoint,rotatePoint,alongX]
      at hh ⊢ <;> omega

theorem upper (hv : Accepted) (hc : Complete) :
    ∃ xs : List Point, xs.Nodup ∧ xs.length = 4 ∧
      ∀ p ∈ xs, (R : Int) < alongX b p ∧ -(R : Int)-86 ≤ p.2 ∧ (run s n).board p = true := by
  let u := pose (aim b) (offset b X Y) s
  have hp (i : Nat) : (run u i).pos = project b X Y (run s i).pos := by
    unfold u;rw [pose_run];rfl
  have hb (q : Point) : (run u n).board q = (run s n).board (recover b X Y q) := by
    unfold u;rw [pose_run];rfl
  have hs : ¬ scope b u.pos := h.off _ h.start
  have ht : ¬ scope b (run u n).pos := by rw [hp];exact h.off _ h.stop
  have hi (q : Point) (hq : scope b q) : u.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    apply h.off _ (h.fresh (recover b X Y q) hm)
    rwa [redo]
  have hj (q : Point) (hq : scope b q) (hh : (run u n).board q = true) : small q := by
    rw [hb] at hh
    have := (h.near (recover b X Y q) (by rwa [redo]) hh).1
    rwa [redo] at this
  obtain ⟨z,hz,he,hm⟩ := h.tip
  obtain ⟨ys,hd,hy,hy'⟩ := four hv hc hs ht hi hj hz (by rwa [hb,undo]) he
  refine ⟨ys.map (recover b X Y),?_,by rw [List.length_map];exact hy,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map (recover b X Y)
    intro a c hn heq
    exact hn (by simpa only [redo] using congrArg (project b X Y) heq)
  · intro p hp'
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨hi',ht'⟩ := hy' _ hq
    rw [hb] at ht'
    have ha : scope b (project b X Y (recover b X Y q)) := by rwa [redo]
    exact ⟨h.external _ ha,(h.near _ ha ht').2,ht'⟩

end Wing
end LangtonsAnt.LowBlack.OuterCap
