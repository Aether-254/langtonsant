import ShapeUnequal

/-!
# Exact reductions of the highway conjecture

These equivalences isolate the one unbounded geometric requirement
from uniformly generated finite checks. They do not establish the
requirement or the success of all checks.
-/

namespace LangtonsAnt.Oblique.Test

variable {s : State} {t P : Nat} {m n : Int}

def Genuine (s : State) :=
  ∃ t P : Nat, ∃ v : Point, 0 < P ∧ tilted v ∧ HighwayFrom s t P v

theorem unequal_of_descending (hf : FiniteSupport s.board)
    (hp : 0 < P) (ho : Opposite m n) (hne : n.natAbs ≠ m.natAbs)
    (hh : HighwayFrom s t P (m,n)) : ∃ H, anyUnequal H = true := by
  obtain ⟨B,W,h⟩ := tube_of_translation hp hh ho.normal
  have hn : 0 < n.natAbs := by unfold Opposite at ho; omega
  have hm : 0 < m.natAbs := by unfold Opposite at ho; omega
  refine ⟨W,(anyUnequal_iff W).mpr ⟨s,hf,_,_,t,B,hn,hm,hne,?_⟩⟩
  intro i hi
  have he := h i hi
  have hw := Nat.le_mul_of_pos_right W (scale_positive hn hm)
  unfold stepSize at hw
  omega

theorem genuine_iff :
    (∃ s : State, FiniteSupport s.board ∧ Genuine s) ↔ ∃ H, anyUnequal H = true := by
  constructor
  · rintro ⟨s,hf,t,P,⟨m,n⟩,hp,⟨hm,hn,hne⟩,hh⟩
    change 0 < m.natAbs at hm
    change 0 < n.natAbs at hn
    change n.natAbs ≠ m.natAbs at hne
    by_cases ho : Opposite m n
    · exact unequal_of_descending hf hp ho hne hh
    · have hs : Opposite n (-m) := by unfold Opposite at ho ⊢; omega
      exact unequal_of_descending (finiteSupport_rotate hf .east) hp hs
        (by rw [Int.natAbs_neg]; exact Ne.symm hne) (hh.rotate .east)
  · rintro ⟨H,he⟩
    rw [anyUnequal,Bool.not_eq_true',List.isEmpty_eq_false_iff] at he
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨s,v,hf,_,ht,hh,_⟩ := realize_unequal hb
    have hp := (unequalWord_iff.mp (List.mem_filter.mp hb).2).1
    exact ⟨s,hf,0,b.length,v,hp,ht,hh⟩

def chordCapture := ∀ s : State, FiniteSupport s.board → BoundedChords s

theorem capture_of_highway (h : HighwayConjecture) : chordCapture := by
  intro s hf
  obtain ⟨t,⟨m,n⟩,hd,hh⟩ := h s hf
  change (m = 2 ∨ m = -2) ∧ (n = 2 ∨ n = -2) at hd
  exact (chords_iff hf).mpr ⟨t,104,m,n,by decide,by omega,by omega,hh.1⟩

theorem highway_iff_chord_checks :
    HighwayConjecture ↔ chordCapture ∧ (∀ D, classify (chords D) (chordCap D) = true) := by
  rw [all_chords_iff]
  constructor
  · intro h
    exact ⟨capture_of_highway h,fun s hf _ => h s hf⟩
  · rintro ⟨hc,ht⟩ s hf
    exact ht s hf ((chords_iff hf).mp (hc s hf))

def diagonalCheck (W : Nat) := classify (tube 1 1 W) (tubeCap 1 1 W)

theorem narrow_standard (ho : ∀ H, anyUnequal H = false)
    (hd : ∀ W, diagonalCheck W = true) (hf : FiniteSupport s.board)
    (hs : Narrow s) : EventuallyStandard s := by
  obtain ⟨t,P,m,n,hp,hs,hh⟩ := (narrow_iff hf).mp hs
  by_cases he : n.natAbs = m.natAbs
  · have hz : linear 1 1 (m,n) = 0 := by
      simp [linear]
      unfold Opposite at hs
      omega
    obtain ⟨B,W,hB⟩ := tube_of_translation hp hh hz
    exact (tube_classify_iff (by decide : 0 < 1) (by decide : 0 < 1) W).mp (hd W)
      s hf ⟨t,B,hB⟩
  · obtain ⟨H,hH⟩ := unequal_of_descending hf hp hs he hh
    rw [ho] at hH
    contradiction

theorem highway_iff_separated :
    HighwayConjecture ↔ chordCapture ∧ (∀ H, anyUnequal H = false) ∧
      (∀ W, diagonalCheck W = true) := by
  constructor
  · intro h
    refine ⟨capture_of_highway h,fun H => Bool.eq_false_iff.mpr (fun he => unequal_refutes he h),?_⟩
    intro W
    exact (tube_classify_iff (by decide : 0 < 1) (by decide : 0 < 1) W).mpr
      (fun s hf _ => h s hf)
  · rintro ⟨hc,ho,hd⟩ s hf
    have ha := (chords_iff hf).mp (hc s hf)
    rcases (nonaxial_iff hf).mp ha with h | h
    · exact narrow_standard ho hd hf h
    · have he := narrow_standard ho hd (finiteSupport_rotate hf .east) h
      have hs := he.pose (inverseRotation .east) (0,0)
      rw [pose, translate_zero, rotateState_inverse] at hs
      exact hs

end LangtonsAnt.Oblique.Test
