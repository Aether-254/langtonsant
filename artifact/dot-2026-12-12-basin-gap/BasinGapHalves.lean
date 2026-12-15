import BasinGapRun
import BasinFordReport

/-!
# Each entrance parity separately has a strict surplus off equality

The result does not depend on how the heading at onset is aligned
to the dominant axis. The two halves are counted by time parity
relative to that onset.
-/
namespace LangtonsAnt.Basin.Gap
open Ford Ripple.Fibre

def half (s : State) (T P r : Nat) :=
  ((rankZeroReps P (readColor (run s T))).filter fun i => decide (i%2=r)).length

variable {s : State} {P T r K : Nat} {v : Point}

theorem same_axis (s : State) (k : Nat) :
    axis s k=if k%2=0 then s.dir.horizontal else !s.dir.horizontal := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [alternate,ih]
    split <;> split <;> first | rfl | omega | exact Bool.not_not _

theorem event_iff (s : State) (i : Nat) (hr : r<2) :
    axis s i=axis s r ↔ i%2=r := by
  rw [same_axis,same_axis]
  cases s.dir.horizontal <;> split <;> split <;> simp <;> omega

theorem to_half (s : State) (T P : Nat) (v : Point) (hr : r<2) :
    (bucket (course s T v) P (rotatePoint (Screen.facing v) v)
      (axis (course s T v) r)).length=half s T P r := by
  rw [bucket,List.length_map,events,course_word,half]
  have he : (fun i => decide (axis (course s T v) i=axis (course s T v) r))=
      (fun i => decide (i%2=r)) := by
    funext i
    simp only [event_iff _ i hr]
  rw [he]

theorem threshold (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (b : Bool) (hb : (bucket s P v b).length≤v.1.natAbs) :
    P=2*v.1.natAbs := by
  let A := s.pos.1+(2*P*P:Nat)+1
  have hh : Thin s A b := by
    intro X hx
    exact single h hp hv hb (fun i hi => by have := prefix_bound s i;unfold A at hx;omega)
  obtain ⟨_,hf⟩ := hh.forward h hp hv (by unfold A;omega)
  exact hf.period h

theorem half_threshold (h : HighwayFrom s T P v) (hp : 0<P)
    (hr : r<2) (hl : half s T P r≤peak v) : P=2*peak v := by
  let a := course s T v
  have hh := threshold (course_moves h) hp (positive h hp) (axis a r)
  unfold a at hh
  rw [to_half _ _ _ _ hr,Screen.face,Int.natAbs_natCast] at hh
  exact hh hl

theorem sum (h : HighwayFrom s T P v) (hp : 0<P) (hk : Grows (volume s) P K) :
    half s T P 0+half s T P 1=K := by
  let a := course s T v
  let w := rotatePoint (Screen.facing v) v
  rw [←to_half _ _ _ v (by decide : 0<2),←to_half _ _ _ v (by decide : 1<2),
    ←(occupied h hp).mp hk,←course_word s T v]
  change (bucket a P w (axis a 0)).length+(bucket a P w (axis a 1)).length=
    (rankZeroReps P (readColor a)).length
  rw [alternate]
  have hh := partition a P w
  cases axis a 0 <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem both_halves (h : HighwayFrom s T P v) (hp : 0<P) (hne : P≠2*peak v) :
    peak v+1≤half s T P 0 ∧ peak v+1≤half s T P 1 := by
  have hh (r : Nat) (hr : r<2) : peak v+1≤half s T P r := by
    by_cases hl : half s T P r≤peak v
    · exact False.elim (hne (half_threshold h hp hr hl))
    omega
  exact ⟨hh 0 (by decide),hh 1 (by decide)⟩

end LangtonsAnt.Basin.Gap
