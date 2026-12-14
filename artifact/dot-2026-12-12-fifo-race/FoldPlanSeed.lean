import FoldOutlook

/-!
# Using the forecast directly on its synthesized seed

The entry index may be less than the depth at which the seed's
preparation is invisible. The transfer uses half-plane agreement,
rather than assuming a blank half-plane at the entry index.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {B c P T : Nat} {l : List Int} {v : Point} {z : Code.Plan}

theorem Productive.reference (h : Productive B l) (i : Nat) :
    Reference (seed B l) (elapsed B l i) (i,winding B l i) (seed B (climb B l i)) := by
  by_cases he : i=0
  · subst i
    exact Reference.refl _
  have hg := ((live_chain (h.prefix i)).patch (by omega)).copy
  exact mirror_reference hg (h.residual i).survives

theorem Code.Verified.reference (g : Code.Verified B l c z) :
    Reference (seed B l) z.offset (z.entry,z.altitude) (seed z.period z.mark) := by
  have hh := g.works.reference z.entry
  have hs := (g.works.residual z.entry).ready
  rw [←g.mark] at hs
  have he := (hs.unique (test_settled g.accepted (F:=z.period) (by omega))).1
  rw [←g.offset,←g.altitude,←g.mark,he] at hh
  exact hh

theorem Code.Verified.multiple (g : Code.Verified B l c z)
    (hp : 0<P) (h : HighwayFrom (seed B l) T P v) :
    Multiple z.drift z.period v P := by
  apply (primitive_translations (T:=T) g.accepted g.least hp).mp
  apply g.reference.highway_iff.mp
  intro i hi
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact h _ (by omega)

theorem Code.Verified.classify (g : Code.Verified B l c z) (ht : z.offset≤T) (hp : 0<P) :
    HighwayFrom (seed B l) T P v ↔ Multiple z.drift z.period v P := by
  refine ⟨g.multiple hp,?_⟩
  intro hm
  have hh := g.reference.highway_iff.mpr
    ((primitive_translations (T:=0) g.accepted g.least hp).mpr hm)
  intro i hi
  have he := hh (i-z.offset) (Nat.zero_le _)
  rwa [←run_add,←run_add,←Nat.add_assoc,show z.offset+(i-z.offset)=i by omega] at he

theorem Code.Verified.highway (g : Code.Verified B l c z) :
    HighwayFrom (seed B l) z.offset z.period z.drift ∧ NoShorter (seed B l) z.period := by
  have hp := (test_positive g.accepted).2
  exact ⟨(g.classify (Nat.le_refl _) hp).mpr ((primitive_tests g.accepted g.least).mp
    g.accepted),g.reference.noShorter_iff.mpr g.least⟩

#print axioms Productive.reference
#print axioms Code.Verified.reference
#print axioms Code.Verified.multiple
#print axioms Code.Verified.classify
#print axioms Code.Verified.highway

end LangtonsAnt.FreshPieces.Fold
