import ReedGraph

/-!
# A closed surjective one-sided subshift, but not a full-shift factor

This concerns the unrestricted physical read tapes. A homeomorphism
of the underlying spaces need not commute with the shift.
-/
namespace LangtonsAnt.Pigment.Reed
open Chronicle Strata
set_option maxHeartbeats 1000000

theorem predecessor (s : State) : ∃ t, step t=s := by
  let q := move s.pos s.dir.left.left
  have h : move q s.dir=s.pos := by
    unfold q
    cases s with
    | mk b p d =>
      cases p
      cases d <;> simp [move,Direction.left]
  let t : State := ⟨flip s.board q,q,turn (s.board q) s.dir⟩
  have d : turn (t.board t.pos) t.dir=s.dir := by
    change turn (flip s.board q q) (turn (s.board q) s.dir)=s.dir
    rw [flip_same]
    cases s.board q <;> cases s.dir <;> rfl
  have b : flip t.board t.pos=s.board := by
    funext p
    change flip (flip s.board q) q p=_
    by_cases e : p=q
    · simp [e]
    rw [flip_other _ e,flip_other _ e]
  refine ⟨t,?_⟩
  change State.mk (flip t.board t.pos) (move q (turn (t.board t.pos) t.dir))
    (turn (t.board t.pos) t.dir)=s
  rw [b,d,h]

theorem shift_color (s : State) : cut (readColor s)=readColor (step s) := by
  funext n
  change readColor s (n+1)=readColor (run s 1) n
  unfold readColor
  rw [←run_add,Nat.add_comm]

theorem onto (x : Stream) : Physical x ↔ ∃ y, Physical y ∧ cut y=x := by
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨t,rfl⟩ := predecessor s
    exact ⟨_,⟨t,rfl⟩,shift_color t⟩
  rintro ⟨_,⟨s,rfl⟩,rfl⟩
  exact ⟨step s,(shift_color _).symm⟩

theorem subshift : Closed Physical ∧ ∀ x, Physical x ↔ ∃ y, Physical y ∧ cut y=x :=
  ⟨Chronicle.closed,onto⟩

theorem no_constant (b : Bool) : ¬Physical (fun _ => b) := by
  intro h
  have t : Prefix Physical [b,b,b,b,b] := ⟨_,h,rfl⟩
  have v := Calyx.no_circle (all_prefix.mp t)
  cases b <;> revert v <;> decide

theorem fixed {x : Stream} (a : Physical x) : cut x≠x := by
  intro h
  have z : x=(fun _ => x 0) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => exact (congrFun h n).trans ih
  exact no_constant (x 0) (z ▸ a)

theorem no_intertwiner (f : Stream → Stream)
    (target : ∀ x, Physical (f x)) (commute : ∀ x, cut (f x)=f (cut x)) : False :=
  fixed (target (fun _ => false)) (commute _)

#print axioms predecessor
#print axioms subshift
#print axioms no_constant
#print axioms fixed
#print axioms no_intertwiner
end LangtonsAnt.Pigment.Reed
