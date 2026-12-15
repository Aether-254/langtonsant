import CompassData

/-!
# A finite path with no observed return

When the initial head sits on black, remove that single mark and
reverse the initial heading. Until the start is queried again the
position samples agree. The modified path starts white and its
initial support is smaller by one.
-/
namespace LangtonsAnt.Pigment.Parallax
open Compass Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {R n k : Nat} {f : FiniteState} {s t : State}

def clean (f : FiniteState) : FiniteState :=
  ⟨f.black.erase f.pos,f.pos,f.dir.right.right⟩

theorem clean_box (box : Bounded f.toState R) : Bounded (clean f).toState R := by
  intro p h
  have m : p∈f.black.erase f.pos := of_decide_eq_true h
  exact box p (decide_eq_true (List.mem_of_mem_erase m))

theorem clean_white (d : f.black.Nodup) : readColor (clean f).toState 0=false := by
  change decide (f.pos∈f.black.erase f.pos)=false
  exact decide_eq_false d.not_mem_erase

theorem clean_count (ink : readColor f.toState 0=true) :
    (clean f).black.length+1=f.black.length := by
  have m : f.pos∈f.black := of_decide_eq_true ink
  have l := List.length_pos_of_mem m
  change (f.black.erase f.pos).length+1=_
  rw [List.length_erase_of_mem m]
  omega

theorem clean_turn (d : f.black.Nodup) (ink : readColor f.toState 0=true) :
    (step (clean f).toState).dir=(step f.toState).dir := by
  change turn (readColor (clean f).toState 0) f.dir.right.right=turn (readColor f.toState 0) f.dir
  rw [clean_white d,ink]
  cases f.dir <;> rfl

theorem clean_path (d : f.black.Nodup) (ink : readColor f.toState 0=true)
    (away : ¬Back f.toState n) (l : k≤n) :
    (run (clean f).toState k).pos=(run f.toState k).pos := by
  cases k with
  | zero => rfl
  | succ j =>
    have a := clean_turn d ink
    have b : (run (clean f).toState 1).pos=(run f.toState 1).pos := by
      change move f.pos (step (clean f).toState).dir=move f.pos (step f.toState).dir
      rw [a]
    have h : Same (run (clean f).toState 1) (run f.toState 1) j := by
      apply (cylinder b a).mpr
      intro i t
      rw [←run_add]
      have ne : (run f.toState (1+i)).pos≠f.pos :=
        fun e => away ⟨1+i,by omega,by omega,e⟩
      change flip (clean f).toState.board f.pos _=flip f.toState.board f.pos _
      rw [flip_other _ ne,flip_other _ ne]
      change decide (_∈f.black.erase f.pos)=decide (_∈f.black)
      exact decide_eq_decide.mpr (List.mem_erase_of_ne ne)
    rw [show j+1=1+j by omega,run_add,run_add]
    exact (route b a h).1

theorem clean_steps (d : f.black.Nodup) (ink : readColor f.toState 0=true)
    (away : ¬Back f.toState n) :
    steps (clean f).toState n=steps f.toState n := by
  simp only [steps,List.map_inj_left,List.mem_range]
  exact fun _ h => clean_path d ink away (by omega)

theorem clean_skip (d : f.black.Nodup) (ink : readColor f.toState 0=true)
    (away : ¬Back f.toState n) : ¬Back (clean f).toState n := by
  rintro ⟨k,u,v,e⟩
  exact away ⟨k,u,v,(clean_path d ink away (Nat.le_of_lt v)).symm.trans e⟩

#print axioms clean_box
#print axioms clean_white
#print axioms clean_count
#print axioms clean_turn
#print axioms clean_path
#print axioms clean_steps
#print axioms clean_skip
end LangtonsAnt.Pigment.Parallax
