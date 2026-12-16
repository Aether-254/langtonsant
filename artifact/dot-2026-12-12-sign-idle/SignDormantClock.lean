import SignDormantTape

/-!
# Exact physical, affine and contact clocks when no initial ink is queried

The least physical entrance is 9977; it is not the start 10000
of the designated standard phase, nor the later 12080 certificate.
-/

namespace LangtonsAnt.SignTrace.Dormant
open Onset (Clocks)
open Signature (Profile Certified)

variable {s : State} {f : FiniteState} {r : Profile}

theorem position (h : Untouched s) (i : Nat) :
    (run s i).pos=addPoint s.pos (rotatePoint s.dir (run blank i).pos) ∧
    (run s i).dir=rotateDir s.dir (run blank i).dir := by
  have he := ((blank_iff _).mp h).trans (tape s).symm
  obtain ⟨hp,hd,_⟩ := prefix_link (n:=i) (matched s).1 (matched s).2
    (fun j _ => congrFun he j)
  rw [clean,translate_run,rotate_run] at hp hd
  exact ⟨hp,hd⟩

theorem motion (h : Untouched s) :
    Oblique.Clock.Fundamental s 9977 104 (rotatePoint s.dir (-2,-2)) := by
  have hh := Oblique.Clock.first_clock
  have he := (blank_iff _).mp h
  have hb {T Q : Nat} {w : Point} (hq : 0<Q) (hw : HighwayFrom s T Q w) :
      9977≤T ∧ 104∣Q := by
    have hs : Repeats (readColor blank) T Q := by
      rw [←he]
      exact fun _ hi => hw.reads_periodic hi
    exact Onset.least (Onset.physical hh) hs hq
  refine ⟨hh.pos,?_,fun _ _ _ hq hw => (hb hq hw).1,
    fun _ _ _ hq hw => Nat.le_of_dvd hq (hb hq hw).2⟩
  intro i hi
  have hg := ((hh.shift.rotate s.dir).translate s.pos) i hi
  rw [(position h (i+104)).1,(position h (i+104)).2,(position h i).1,(position h i).2]
  rw [translate_run,rotate_run,translate_run,rotate_run] at hg
  exact hg

theorem signal_eq (h : Untouched s) : signal s.board s=readColor blank := by
  rw [←(blank_iff _).mp h]
  exact funext (fun i => ((Onset.white _ _ _).mpr (h i)).symm)

theorem clocks (h : Untouched s) :
    Clocks s s.board 9977 9977 0 104 (rotatePoint s.dir (-2,-2)) := by
  refine ⟨motion h,?_,fun i _ => (Onset.white _ _ _).mpr (h i),fun _ _ => Nat.zero_le _⟩
  rw [signal_eq h]
  exact Onset.physical Oblique.Clock.first_clock

theorem step (h : Untouched s) : Affine s 9977 104 12 := by
  obtain ⟨e,he⟩ := Onset.primitive (clocks h)
  have ha := he 12080 (by decide)
  have hb := AffineCheck.blank_step 12080 (Nat.le_refl _)
  rw [sum,signal_eq h] at ha
  rw [sum,signal_eq (s:=blank) (fun _ => rfl)] at hb
  exact (ha.symm.trans hb) ▸ he

def preset (dir : Direction) : Profile :=
  ⟨9977,9977,0,104,rotatePoint dir (-2,-2),12⟩

theorem preset_iff (f : FiniteState) :
    Certified f (preset f.dir) ↔ readColor f.toState=readColor blank := by
  constructor
  · intro hc
    exact (blank_iff _).mp ((Onset.absent hc.clock).mp rfl)
  intro hh
  have h := (blank_iff _).mpr hh
  exact ⟨clocks h,step h⟩

theorem profile (hr : Certified f r) :
    r.L=0 ↔ r=preset f.dir := by
  constructor
  · intro hh
    have h := (Onset.absent hr.clock).mp hh
    exact Signature.unique hr ((preset_iff _).mpr ((blank_iff _).mp h))
  rintro rfl
  rfl

end LangtonsAnt.SignTrace.Dormant
