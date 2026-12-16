import SnowOne
import SnowBend

/-!
# The seventh offset and all counts through fourteen
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Offsets
open Survey

variable {k n V B : Nat}

theorem sixth_iff : Hit B 6 ↔ 14≤B := by
  exact ⟨fun h => Glaze.One.expensive h (Nat.le_refl 6),sixth⟩

def AllowedOffset (B k : Nat) : Prop :=
  2*k<B ∧ (6≤k → 2*k+2≤B)

theorem possible (h : Hit B k) : AllowedOffset B k :=
  ⟨necessary h,Glaze.One.expensive h⟩

theorem first_seven (hk : k≤6) : Hit B k ↔ AllowedOffset B k := by
  refine ⟨possible,?_⟩
  intro h
  by_cases hl : k≤5
  · exact (first_six hl).mpr h.1
  rw [show k=6 by omega] at h ⊢
  exact sixth (h.2 (Nat.le_refl 6))

theorem measured (f : FiniteState) (hb : 0<f.black.length) (hd : f.black.Nodup) (t : Nat) :
    11*reach f.toState t=7*t+10*f.black.length+23 ↔
      ∃ k, AllowedOffset f.black.length k ∧ t+11*k=8*f.black.length+3 ∧
        reach f.toState t+7*k=6*f.black.length+4 := by
  rw [Center.parameters f hb t]
  constructor
  · rintro ⟨k,_,ht,hv⟩
    have h : Hit f.black.length k := ⟨f,hd,rfl,t,ht,hv⟩
    exact ⟨k,possible h,ht,hv⟩
  · rintro ⟨k,h,ht,hv⟩
    exact ⟨k,h.1,ht,hv⟩

theorem fourteen (hb : 0<B) (ht : B≤14) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ 11*reach f.toState n=7*n+10*B+23) ↔
    ∃ k, AllowedOffset B k ∧ n+11*k=8*B+3 ∧ V+7*k=6*B+4 := by
  constructor
  · rintro ⟨f,hd,rfl,rfl,he⟩
    exact (measured f hb hd n).mp he
  · rintro ⟨k,hk,hn,hv⟩
    have hu : k≤6 := by have := hk.1;omega
    obtain ⟨f,hd,hb',m,hm,hw⟩ := (first_seven hu).mpr hk
    rw [show m=n by omega] at hw
    exact ⟨f,hd,hb',by omega,by omega⟩

/-- The smallest genuine missing offset: it passes 2k<B. -/
theorem first_hole : 2*6<13 ∧ ¬Hit 13 6 ∧ Hit 14 6 := by
  rw [sixth_iff,sixth_iff]
  decide

#print axioms sixth_iff
#print axioms possible
#print axioms first_seven
#print axioms measured
#print axioms fourteen
#print axioms first_hole
end LangtonsAnt.Oblique.Clock.Snow.Offsets
