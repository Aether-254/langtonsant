import FoldReference

/-!
# Transferring a classification from synthesized seeds

The accepted lists are complete up to a choice of phase and spatial
translation. In particular it suffices to prove eventual standardness
for the finite family of synthesized seeds.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s u : State} {v w : Point} {P n t : Nat}

theorem Reference.highway_iff (h : Reference s t w u) :
    HighwayFrom (run s t) n P v ↔ HighwayFrom u n P v := by
  unfold HighwayFrom
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [←run_add,←run_add,(h (i+P)).1.1,(h i).1.1,(h (i+P)).1.2.1,(h i).1.2.1]
  simp only [addPoint,Prod.ext_iff]
  constructor <;> rintro ⟨⟨hx,hy⟩,hd⟩ <;> exact ⟨⟨by omega,by omega⟩,hd⟩

theorem Reference.standard_iff (h : Reference s t w u) :
    StandardHighwayFrom (run s t) n v ↔ StandardHighwayFrom u n v := by
  unfold StandardHighwayFrom
  rw [h.highway_iff]
  have he : readColor (run s t)=readColor u := by
    funext i
    have hh := (h i).2
    rwa [readColor,run_add] at hh
  rw [he]

theorem Reference.eventual_iff (h : Reference s t w u) :
    EventuallyStandard s ↔ EventuallyStandard u := by
  constructor
  · intro hs
    obtain ⟨n,x,hd,hx⟩ := hs.run t
    exact ⟨n,x,hd,h.standard_iff.mp hx⟩
  · rintro ⟨n,x,hd,hx⟩
    exact EventuallyStandard.of_run (n:=t) ⟨n,x,hd,h.standard_iff.mpr hx⟩

/-- A fixed-drift classification reduces exactly to the synthesized
representatives, not merely to existence of some translating orbit. -/
theorem standard_iff_seeds (hm : 0<v.1) :
    (∀ (s : State) (T : Nat), FiniteSupport s.board → HighwayFrom s T P v → EventuallyStandard s)
    ↔ ∀ ys, accepts v P ys=true → EventuallyStandard (seed P ys) := by
  constructor
  · intro h ys hy
    rw [accepts,Bool.and_eq_true] at hy
    exact h _ 0 (seed_finite P ys) (test_highway hy.2)
  · intro h s T hf hh
    obtain ⟨_,_,ys,_,_,ha,hr⟩ := hh.fold_reference hf hm 0
    exact hr.eventual_iff.mpr (h ys ha)

/-- Conversely, any nonstandard tail yields a nonstandard synthesized
seed, with no preperiod. -/
theorem nonstandard_iff_seed (hm : 0<v.1) :
    (∃ (s : State) (T : Nat), FiniteSupport s.board ∧ HighwayFrom s T P v ∧ ¬EventuallyStandard s)
    ↔ ∃ ys, accepts v P ys=true ∧ ¬EventuallyStandard (seed P ys) := by
  constructor
  · rintro ⟨s,T,hf,hh,hn⟩
    obtain ⟨_,_,ys,_,_,ha,hr⟩ := hh.fold_reference hf hm 0
    exact ⟨ys,ha,fun hs => hn (hr.eventual_iff.mpr hs)⟩
  · rintro ⟨ys,hy,hn⟩
    rw [accepts,Bool.and_eq_true] at hy
    exact ⟨_,0,seed_finite P ys,test_highway hy.2,hn⟩

#print axioms Reference.highway_iff
#print axioms Reference.standard_iff
#print axioms Reference.eventual_iff
#print axioms standard_iff_seeds
#print axioms nonstandard_iff_seed

end LangtonsAnt.FreshPieces.Fold
