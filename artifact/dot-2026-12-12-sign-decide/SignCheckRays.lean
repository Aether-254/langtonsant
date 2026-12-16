import SignTraceAffine
import ChordInspect

/-!
# From forward ray membership to actual future queries

The imported geometric test checks the first P phases and the
entire forward arithmetic ray through each. For a true translation
of positive period, this is exactly the set of future query sites.
-/

namespace LangtonsAnt.SignTrace.AffineCheck
open Oblique.Footprint (ray Future touches)

variable {s : State} {f : FiniteState} {U P : Nat} {v p : Point}

theorem shifted (h : HighwayFrom f.toState U P v) :
    HighwayFrom (f.run U).toState 0 P v := by
  rw [FiniteState.toState_run]
  intro i _
  simpa only [←run_add,Nat.add_assoc] using h (U+i) (by omega)

theorem stride (h : HighwayFrom s 0 P v) (i : Nat) :
    (run s (i+P)).pos=addPoint v (run s i).pos := by
  rw [(h i (Nat.zero_le _)).1]
  simp [addPoint,Int.add_comm]

theorem blocks (h : HighwayFrom s 0 P v) (i k : Nat) :
    (run s (i+P*k)).pos=ray v (run s i).pos k := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,Oblique.Footprint.zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,stride h,ih,Oblique.Footprint.more]

theorem future (hp : 0<P) (h : HighwayFrom s 0 P v) :
    Future s P v p ↔ ∃ j, (run s j).pos=p := by
  constructor
  · rintro ⟨i,k,_,rfl⟩
    exact ⟨_,blocks h i k⟩
  rintro ⟨j,rfl⟩
  exact Oblique.Footprint.reached hp (fun i _ => stride h i)

theorem touches_exact (hp : 0<P) (h : HighwayFrom f.toState U P v) :
    touches (f.run U) P v p=true ↔ ∃ i, U≤i ∧ (run f.toState i).pos=p := by
  rw [Oblique.Footprint.touches_iff,future hp (shifted h),FiniteState.toState_run]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨U+j,by omega,by rw [run_add,hj]⟩
  rintro ⟨i,hi,he⟩
  obtain ⟨j,rfl⟩ := Nat.le.dest hi
  exact ⟨j,by rw [←run_add,he]⟩

def clear (f : FiniteState) (U P : Nat) (v : Point) :=
  f.black.all fun p => !(touches (f.run U) P v p)

theorem clear_iff (hp : 0<P) (h : HighwayFrom f.toState U P v) :
    clear f U P v=true ↔ Away f U := by
  simp only [clear,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro hc i hi hi'
    have he := (touches_exact hp h).mpr ⟨i,hi,rfl⟩
    rw [hc _ hi'] at he
    contradiction
  intro ha p hmem
  apply Bool.eq_false_iff.mpr
  intro hw
  obtain ⟨i,hi,he⟩ := (touches_exact hp h).mp hw
  exact ha i hi (he.symm ▸ hmem)

end LangtonsAnt.SignTrace.AffineCheck
