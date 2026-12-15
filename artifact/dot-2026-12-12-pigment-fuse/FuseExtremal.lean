import FuseCard
import FuseTranslation

/-!
# Sharp 11-cell lower bound for the immediate cyclic read word

The tied starting offsets are 12 and 83 in the convention used by
this packet (14 and 85 modulo 104 in the certified word).
They are distinct even up to translation and quarter turn.
-/
namespace LangtonsAnt.Pigment.Fuse
open Dial
set_option maxHeartbeats 0
variable {f : FiniteState} {s : State} {i : Fin 104}

def Equivalent (s t : State) : Prop := ∃ r v, translate v (rotateState r s)=t

def First (s : State) := Equivalent s (bare 12).toState
def Second (s : State) := Equivalent s (bare 83).toState

theorem Equivalent.signal (h : Equivalent s (bare i).toState) : Signal s i := by
  obtain ⟨r,v,e⟩ := h
  intro k
  have c := bare_signal i k
  rw [←e,translate_readColor,rotate_readColor] at c
  exact c

theorem different (a : First s) (b : Second s) : False := by
  have e := Signal.unique (Equivalent.signal a) (Equivalent.signal b)
  exact (by decide : (12 : Fin 104) ≠ 83) e

theorem Signal.eleven (h : Signal f.toState i) : 11≤f.black.length :=
  Nat.le_trans (cardinal i).1 h.lower

theorem Signal.rigid (h : Signal f.toState i) (cap : f.black.length≤11) :
    (i.val=12 ∧ First f.toState) ∨ (i.val=83 ∧ Second f.toState) := by
  have bound := (cardinal i).1
  have low := h.lower
  have tight := h.tight (by omega)
  rcases (cardinal i).2.2.1.mp (by omega) with a|a
  · left
    exact ⟨a,by rw [show i=(12 : Fin 104) from Fin.ext a] at tight;exact tight⟩
  right
  exact ⟨a,by rw [show i=(83 : Fin 104) from Fin.ext a] at tight;exact tight⟩

private theorem eleven_cases (i : Fin 104) (h : i.val=12 ∨ i.val=83) :
    (bare i).black.Nodup ∧ (bare i).black.length=11 ∧
    HighwayFrom (bare i).toState 0 104 (2,-2) :=
  ⟨rewind_nodup _,(cardinal i).2.2.1.mpr h,bare_highway i⟩

theorem sharp :
    ((bare 12).black.Nodup ∧ (bare 12).black.length=11 ∧
      HighwayFrom (bare 12).toState 0 104 (2,-2)) ∧
    ((bare 83).black.Nodup ∧ (bare 83).black.length=11 ∧
      HighwayFrom (bare 83).toState 0 104 (2,-2)) :=
  ⟨eleven_cases 12 (Or.inl rfl),eleven_cases 83 (Or.inr rfl)⟩

theorem phase_profile (i : Fin 104) :
    (bare i).black.Nodup ∧ Signal (bare i).toState i ∧
    (∀ f : FiniteState, Signal f.toState i → (bare i).black.length≤f.black.length) ∧
    11≤(bare i).black.length ∧ (bare i).black.length≤22 ∧
    ((bare i).black.length=11 ↔ i.val=12 ∨ i.val=83) ∧
    ((bare i).black.length=22 ↔ i.val=39) :=
  ⟨rewind_nodup _,bare_signal i,fun _ h => h.lower,cardinal i⟩

theorem cyclic_iff (cap : f.black.length≤11) :
    (∃ i, Signal f.toState i) ↔ First f.toState ∨ Second f.toState := by
  constructor
  · rintro ⟨i,h⟩
    exact (h.rigid cap).imp And.right And.right
  rintro (a|b)
  · exact ⟨12,Equivalent.signal a⟩
  exact ⟨83,Equivalent.signal b⟩

#print axioms different
#print axioms Signal.eleven
#print axioms Signal.rigid
#print axioms sharp
#print axioms phase_profile
#print axioms cyclic_iff
end LangtonsAnt.Pigment.Fuse
