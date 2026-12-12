import NotchCapSound
import NotchFrame

/-!
# Coordinate interpretation of the asymmetric crops

The flag selects the eastern (false) or western (true) extremal
three columns. At the highest mark on that side, construct a crop
using trace-hull domination. The western crop is quarter-turned,
not reflected: reflection alone would change the ant rule.
-/
namespace LangtonsAnt.LowBlack.Caps
open VirginCorner TraceHull

def alongX (b : Bool) (p : Point) := if b then -p.1 else p.1
def tilt (b : Bool) : Direction := if b then .east else .north
def shift (b : Bool) (X Y : Int) : Point := if b then (2-Y,4-X) else (3-X,2-Y)
def crop (b : Bool) (X Y : Int) (p : Point) := place (tilt b) (shift b X Y) p
def undo (b : Bool) (X Y : Int) (p : Point) := Notch.localPoint (tilt b) (shift b X Y) p

structure Wing (s : State) (n R : Nat) (b : Bool) (X Y : Int) : Prop where
  start : Small R s.pos
  stop : Small R (run s n).pos
  fresh : ∀ z, s.board z = true → Small R z
  far : (R : Int)+8 ≤ X
  high : -(R : Int) ≤ Y
  witness : ∃ p, (run s n).board p = true ∧ (R : Int) < alongX b p ∧ p.2 = Y
  rim : ∀ p, (run s n).board p = true → (R : Int) < alongX b p →
    X-2 ≤ alongX b p ∧ alongX b p ≤ X ∧ p.2 ≤ Y

private theorem undo_crop (b : Bool) (X Y : Int) (p : Point) :
    undo b X Y (crop b X Y p) = p :=
  Notch.localPoint_place _ _ _

private theorem crop_undo (b : Bool) (X Y : Int) (p : Point) :
    crop b X Y (undo b X Y p) = p :=
  Notch.place_localPoint _ _ _

private theorem small_along {R : Nat} {p : Point} (hs : Small R p) (b : Bool) :
    alongX b p ≤ (R : Int) := by
  unfold Small at hs
  unfold alongX;split <;> omega

namespace Wing
variable {s : State} {n R : Nat} {b : Bool} {X Y : Int} (h : Wing s n R b X Y)
include h

private theorem roof (i : Nat) (hi : i ≤ n)
    (hd : (R : Int) < alongX b (run s i).pos) :
    alongX b (run s i).pos ≤ X ∧ (run s i).pos.2 ≤ Y := by
  obtain ⟨j,_,hx,hy,hm⟩ := orthant s n i hi (tilt b)
  have hl : alongX b (run s i).pos ≤ alongX b (run s j).pos ∧
      (run s i).pos.2 ≤ (run s j).pos.2 := by
    cases b <;> simp [tilt,rotatePoint,alongX] at hx hy ⊢ <;> omega
  rcases hm with he | he | he
  · rw [he] at hl;have := small_along h.start b;omega
  · rw [he] at hl;have := small_along h.stop b;omega
  · have ht : (run s n).board (run s j).pos = true := by
      cases hn : (run s n).board (run s j).pos
      case true => rfl
      have hg : s.board (run s j).pos = true := by
        cases hh : s.board (run s j).pos <;> simp [hn,hh] at he ⊢
      have := small_along (h.fresh _ hg) b;omega
    have := h.rim _ ht (by omega)
    omega

private theorem off (z : Point) (hz : Small R z) : ¬ Inside b (crop b X Y z) := by
  have hh := small_along hz b
  have hx := h.far
  cases b <;> simp [Inside,crop,place,shift,tilt,addPoint,rotatePoint,width,height,alongX] at hh ⊢ <;> omega

private theorem legal (i : Nat) (hi : i ≤ n) : Legal b (crop b X Y (run s i).pos) := by
  have hx := h.far
  have hh := h.roof i hi
  cases b <;> simp [Legal,crop,place,shift,tilt,addPoint,rotatePoint,width,height,alongX] at hh ⊢ <;> omega

private theorem bounds (z : Point) (hi : Inside b (crop b X Y z)) :
    (R : Int) < alongX b z ∧ -(R : Int)-2 ≤ z.2 := by
  have hx := h.far
  have hy := h.high
  cases b <;> simp [Inside,crop,place,shift,tilt,addPoint,rotatePoint,width,height,alongX] at hi ⊢ <;> omega

private theorem empty (z : Point) (hi : Inside b (crop b X Y z)) (hg : Gap b (crop b X Y z)) :
    (run s n).board z = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  have hh := (h.rim z hb (h.bounds _ hi).1).1
  cases b <;> simp [Gap,crop,place,shift,tilt,addPoint,rotatePoint,alongX] at hg hh <;> omega

private theorem edge : ∃ z, Inside b (crop b X Y z) ∧ Edge b (crop b X Y z) ∧
    (run s n).board z = true := by
  obtain ⟨z,hb,hx,hy⟩ := h.witness
  have hh := h.rim z hb hx
  refine ⟨z,?_,?_,hb⟩ <;>
    cases b <;> simp [Inside,Edge,crop,place,shift,tilt,addPoint,rotatePoint,width,height,alongX] at hh ⊢ <;> omega

theorem cost_at_top :
    ∃ xs : List Point, xs.Nodup ∧ cost b ≤ xs.length ∧
      ∀ p ∈ xs, (R : Int) < alongX b p ∧ -(R : Int)-2 ≤ p.2 ∧ (run s n).board p = true := by
  let u := pose (tilt b) (shift b X Y) s
  have hp (i : Nat) : (run u i).pos = crop b X Y (run s i).pos := by
    unfold u;rw [pose_run];rfl
  have hb (i : Nat) (q : Point) : (run u i).board q = (run s i).board (undo b X Y q) := by
    unfold u;rw [pose_run];rfl
  have hs : ¬ Inside b u.pos := h.off _ h.start
  have ht : ¬ Inside b (run u n).pos := by rw [hp];exact h.off _ h.stop
  have hi (q : Point) (hq : Inside b q) : u.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    apply h.off _ (h.fresh (undo b X Y q) hm)
    rwa [crop_undo]
  have hl (i : Nat) (he : i ≤ n) : Legal b (run u i).pos := by
    rw [hp];exact h.legal i he
  have hg (q : Point) (hq : Inside b q) (he : Gap b q) : (run u n).board q = false := by
    rw [hb]
    exact h.empty _ (by rwa [crop_undo]) (by rwa [crop_undo])
  obtain ⟨z,hz,he,hm⟩ := h.edge
  obtain ⟨ys,hd,hy,hy'⟩ := cap_cost b u n hs ht hi hl hg
    ⟨_,hz,he,by rwa [hb,undo_crop]⟩
  refine ⟨ys.map (undo b X Y),?_,by rw [List.length_map];exact hy,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map (undo b X Y)
    intro a c hn heq
    exact hn (by simpa only [crop_undo] using congrArg (crop b X Y) heq)
  · intro p hp'
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨hi',ht'⟩ := hy' _ hq
    have hh := h.bounds (undo b X Y q) (by rwa [crop_undo])
    rw [hb] at ht'
    exact ⟨hh.1,hh.2,ht'⟩

end Wing
end LangtonsAnt.LowBlack.Caps

