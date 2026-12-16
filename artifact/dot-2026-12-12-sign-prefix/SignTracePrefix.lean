import SignPrefixMask

/-!
# Phase and future predictions from the scalar observations alone

The characterization of valid inputs is finite and unconditional.
Prediction is conditional on an already translating standard tail.
The observer is not given the phase origin or the absolute pose.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open LangtonsAnt.Onset (guide)
open BlackCountBound.Sluice.HueMarks (cost)
open Decode (Active)
open Delta (EndAt)

variable {s : State} {U t n i : Nat} {v : Point} {H : Nat → Nat}

theorem language (hs : StandardHighwayFrom s U v) :
    decode H=some i ↔ i<104 ∧ Eql H (cost (run s (U+i))) 24 := by
  rw [valid]
  have hh (hi : i<104) : cost (run s (U+i))=cost (run guide i) := by
    funext j
    rw [at_all hs (Decode.realizes hs i 0).1,show phase U (U+i)=i by unfold phase;omega]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨hi,by rwa [hh hi]⟩
  rintro ⟨hi,he⟩
  rw [hh hi] at he
  exact ⟨hi,he⟩

theorem decoded (hs : StandardHighwayFrom s U v) (ht : Active s t) :
    decode (cost (run s t))=some (phase U t) :=
  valid.mpr ⟨by unfold phase;omega,fun j _ => at_all hs ht j⟩

theorem forecast (hs : StandardHighwayFrom s U v) (ht : Active s t) :
    ∃ i, decode (cost (run s t))=some i ∧ EndAt s t (t+lag i) ∧
      ∀ j, cost (run s t) j=cost (run guide i) j ∧
        readColor s (t+j)=standardColor (i+j) := by
  refine ⟨_,decoded hs ht,?_,?_⟩
  · obtain ⟨p,w,hp,h⟩ := ht
    exact rewind hs h hp
  intro j
  refine ⟨at_all hs ht _,?_⟩
  rw [←identify hs ht]
  exact physical_bits hs ht j

def Predicts (s : State) (n : Nat) : Prop :=
  ∀ t u, Active s t → Active s u → Eql (cost (run s t)) (cost (run s u)) n →
    cost (run s t)=cost (run s u)

def Reveals (s : State) (n : Nat) : Prop :=
  ∀ t u, Active s t → Active s u → Eql (cost (run s t)) (cost (run s u)) n →
    ∀ D E, EndAt s t D → EndAt s u E → D-t=E-u

theorem predicts (hs : StandardHighwayFrom s U v) (n : Nat) :
    Predicts s n ↔ 24≤n := by
  rw [←sharp hs n]
  constructor
  · intro h a b ha hb he
    have hx := h _ _ ha hb he
    rw [←identify hs ha,←identify hs hb,hx]
  intro h a b ha hb he
  funext j
  rw [at_all hs ha,at_all hs hb,h _ _ ha hb he]

theorem reveals (hs : StandardHighwayFrom s U v) (n : Nat) :
    Reveals s n ↔ 24≤n := by
  constructor
  · intro h
    by_cases hn : 24≤n
    · exact hn
    have he := h _ _ (Decode.realizes hs 18 0).1 (Decode.realizes hs 33 0).1
      (fun j hj => (alias hs).1 j (by omega)) _ _ (time hs 18) (time hs 33)
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at he
    exact (show lag 18≠lag 33 by decide) he |>.elim
  intro hn a b ha hb he D E hd hu
  have hp := (sharp hs n).mpr hn _ _ ha hb he
  obtain ⟨p,w,hl,h⟩ := ha
  obtain ⟨q,z,hr,h'⟩ := hb
  rw [Delta.unique hd (rewind hs h hl),Delta.unique hu (rewind hs h' hr),hp,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem blank (t : Nat) (ht : 9977≤t) :
    decode (cost (run LangtonsAnt.blank t))=some (phase 10000 t) := by
  apply decoded Oblique.Clock.first_standard
  exact ⟨104,(-2,-2),by decide,fun i hi => Oblique.Clock.first_clock.shift i (by omega)⟩

end LangtonsAnt.SignTrace.Pulse.Prefix
