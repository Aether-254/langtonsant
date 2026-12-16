import SignTraceDormant

/-!
# Resetting the reference at every time shift

The starting state at t is the full finite state g=f.run t.
Positions stay absolute, query indices restart at zero and the
Hamming reference becomes g.toState.board, not f.toState.board.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)
open Oblique.Clock (Fundamental)

def relative (f : FiniteState) (r : Profile) (t : Nat) : Profile :=
  let g := f.run t
  let U := r.u-t
  let L := Signature.cutoff g U r.p r.v
  ⟨U,Signature.affineStart g U L r.p,L,r.p,r.v,r.d⟩

variable {f : FiniteState} {r : Profile} {t T Q : Nat} {w : Point}

theorem law (f : FiniteState) (t T Q : Nat) (w : Point) :
    HighwayFrom (f.run t).toState T Q w ↔ HighwayFrom f.toState (t+T) Q w := by
  rw [FiniteState.toState_run]
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := Nat.le.dest (show t≤i by omega)
    have he := h j (by omega)
    rw [←run_add,←run_add,←Nat.add_assoc,hj] at he
    exact he
  intro h i hi
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact h (t+i) (by omega)

theorem motion (hr : Certified f r) (t : Nat) :
    Fundamental (f.run t).toState (r.u-t) r.p r.v := by
  have hm := hr.clock.motion
  refine ⟨hm.pos,(law _ _ _ _ _).mpr ?_,?_,?_⟩
  · exact fun i hi => hm.shift i (by omega)
  · intro i P v hp hh
    have := hm.entry _ _ _ hp ((law _ _ _ _ _).mp hh)
    omega
  intro i P v hp hh
  exact hm.least _ _ _ hp ((law _ _ _ _ _).mp hh)

theorem concatenate (f : FiniteState) (t i : Nat) :
    (f.run t).run i=f.run (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ];exact congrArg FiniteState.step ih

theorem growth (hr : Certified f r) (t : Nat) :
    Signature.rise (f.run t) (r.u-t) r.p=r.d := by
  have he := Signature.rise_eq hr.clock (show r.u≤t+(r.u-t) by omega) hr.step
  rw [Signature.rise,concatenate]
  exact he

theorem reset (hr : Certified f r) (t : Nat) :
    Certified (f.run t) (relative f r t) := by
  have hm := motion hr t
  obtain ⟨a,L,hc⟩ := Onset.clocks hm (f.run t).finiteSupport
  have ha := (Signature.starts hm.shift hm.pos hc).2
  have hl := Signature.cutoff_eq hm.shift hm.pos hc
  have hs := Signature.attained hc (U:=r.u-t) (Nat.le_refl _)
  rw [growth hr] at hs
  simp only [relative,hl,ha]
  exact ⟨hc,hs⟩

theorem fixed (hr : Certified f r) : relative f r 0=r :=
  Signature.unique (reset hr 0) hr

theorem compose (hr : Certified f r) (t i : Nat) :
    relative (f.run t) (relative f r t) i=relative f r (t+i) := by
  have h := reset (reset hr t) i
  rw [concatenate] at h
  exact Signature.unique h (reset hr _)

end LangtonsAnt.SignTrace.Shifts
