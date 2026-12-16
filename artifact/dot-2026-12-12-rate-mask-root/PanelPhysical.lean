import PanelShrink

/-!
# The least read and motion periods from one certified read block
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def panel (s : State) (P : Nat) := (List.range P).map (readColor s)

variable {s : State} {P Q r k : Nat} {l : List Bool}

theorem panel_size (s : State) (P : Nat) : (panel s P).length=P := by
  simp [panel]

theorem panel_exact (hp : 0<P) (h : ReadPeriod P (readColor s)) :
    atBit (panel s P)=readColor s := by
  funext i
  rw [atBit,panel_size,panel,List.getElem?_map,List.getElem?_range (Nat.mod_lt i hp)]
  exact h.mod_eq i

theorem panel_least (hp : 0<P) (h : ReadPeriod P (readColor s)) :
    LeastReadPeriod (rootLen (panel s P)) (readColor s) := by
  have hl := root_least (l:=panel s P) (by rwa [panel_size])
  rwa [panel_exact hp h] at hl

theorem physical_root (h : LeastReadPeriod Q (readColor s)) :
    HighwayFrom s 0 Q (vector s 0 Q) ∧ vector s 0 Q≠(0,0) := by
  obtain ⟨w,hw⟩ := (root_spectrum h Q).2.2.mpr (Nat.dvd_refl Q)
  have he : vector s 0 Q=w := by
    rw [vector,(hw 0 (Nat.le_refl 0)).1]
    apply Prod.ext <;> simp only [subPoint] <;> omega
  rw [he]
  exact ⟨hw,hw.drift_ne_zero h.1⟩

theorem returned_root (h : seek l=some (r,k)) :
    let s := chosen l r
    let P := tick (half l.length) k
    let Q := rootLen (panel s P)
    0<Q ∧ Q∣P ∧ P=Nat.lcm (2*half l.length) Q ∧
      HighwayFrom s 0 Q (vector s 0 Q) ∧ vector s 0 Q≠(0,0) ∧
      ∀ R, (Echo s R ↔ Q∣R) ∧ (Travel s R ↔ Q∣R) := by
  obtain ⟨hf,hp,_⟩ := attempt_iff.mp (picked h).2.2
  have hq := panel_least hp.positive hp.period
  obtain ⟨hh,hv⟩ := physical_root hq
  exact ⟨hq.1,hq.dvd hp.period,hp.align hf hq,hh,hv,fun R =>
    ⟨(root_spectrum hq R).1,(root_spectrum hq R).2.1⟩⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.panel_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.panel_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.panel_least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.physical_root
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.returned_root
