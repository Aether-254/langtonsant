import BasinFordModel

/-!
# Both tied axes are ballistic, forcing a two-step diagonal period

A shift identity for consecutive positions gives the corresponding
heading identity one tick later. The given translational symmetry
then propagates it back to the exact onset.
-/
namespace LangtonsAnt.Basin.Ford
open Ripple.Fibre

def unit (z : Int) : Int := if 0≤z then 1 else -1

def corner (v : Point) : Point := (unit v.1,unit v.2)

variable {s : State} {P T : Nat} {v : Point}

theorem any_axis (h : HighwayFrom s T P v) (hp : 0<P) (he : P=2*peak v)
    (r : Direction) (hr : (rotatePoint r v).1=(peak v:Int)) :
    Straight (rotateState r (run s T)) := by
  have hh := (onset h).rotate r
  have hv : 0<(rotatePoint r v).1 := by omega
  have hw : (rankZeroReps P (readColor (rotateState r (run s T)))).length≤
      2*(rotatePoint r v).1.natAbs := by
    rw [hr,Int.natAbs_natCast,←he,rankZeroReps]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  obtain ⟨_,hf⟩ := equality_march hh hp hv hw
  exact hf.straight hh hp

theorem tie (h : HighwayFrom s T P v) (hp : 0<P) (he : P=2*peak v)
    (hd : v.1.natAbs=v.2.natAbs) (i : Nat) :
    (run (run s T) (i+2)).pos=((run (run s T) i).pos.1+(corner v).1,
      (run (run s T) i).pos.2+(corner v).2) := by
  have hh (r : Direction) (hr : (rotatePoint r v).1=(peak v:Int)) :
      (rotatePoint r (run (run s T) (i+2)).pos).1=(rotatePoint r (run (run s T) i).pos).1+1 := by
    have ha := any_axis h hp he r hr i
    unfold Stride at ha
    rw [rotate_run,rotate_run] at ha
    exact ha
  apply Prod.ext
  · simp only [corner,unit]
    split
    · exact hh .north (by simp only [rotatePoint,peak];omega)
    · have := hh .south (by simp only [rotatePoint,peak];omega)
      simp only [rotatePoint] at this
      omega
  · simp only [corner,unit]
    split
    · exact hh .east (by simp only [rotatePoint,peak];omega)
    · have := hh .west (by simp only [rotatePoint,peak];omega)
      simp only [rotatePoint] at this
      omega

theorem heading {a u : Point} {d e : Direction}
    (h : move (a.1+u.1,a.2+u.2) d=((move a e).1+u.1,(move a e).2+u.2)) : d=e := by
  cases d <;> cases e <;> first | rfl | simp only [move,Prod.mk.injEq] at h;omega

theorem recover (s : State) (u : Point)
    (hu : ∀ i : Nat, (run s (i+2)).pos=((run s i).pos.1+u.1,(run s i).pos.2+u.2)) :
    HighwayFrom s 1 2 u := by
  intro n hn
  refine ⟨hu n,?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have hh := hu (k+1)
  change move (run s (k+2)).pos (run s (k+1+2)).dir =
    ((move (run s k).pos (run s (k+1)).dir).1+u.1,
     (move (run s k).pos (run s (k+1)).dir).2+u.2) at hh
  rw [hu k] at hh
  exact heading (u:=u) hh

theorem diagonal (h : HighwayFrom s T P v) (hp : 0<P) (he : P=2*peak v)
    (hd : v.1.natAbs=v.2.natAbs) : HighwayFrom s T 2 (corner v) := by
  have hh := Weave.retime (onset h) hp (recover _ _ (tie h hp he hd))
  intro n hn
  obtain ⟨i,rfl⟩ : ∃ i, n=T+i := ⟨n-T,by omega⟩
  have hx := hh i (Nat.zero_le _)
  rwa [←run_add,←run_add,←Nat.add_assoc] at hx

end LangtonsAnt.Basin.Ford
