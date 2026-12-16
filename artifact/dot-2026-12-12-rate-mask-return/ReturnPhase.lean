import ReturnBlock

/-!
# Every matched stride return of the constructed copy sees the requested ordered mask
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

variable {v : View} {f : FiniteState} {l : List Bool} {U T P i d k : Nat} {w : Point}

theorem reflect_motion (hc : Copy (run v.s U) f.toState)
    (h : HighwayFrom f.toState 0 P w) : HighwayFrom v.s U P w := by
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc,run_add v.s U,run_add v.s U,hc.pos,hc.pos,hc.dir,hc.dir]
  obtain ⟨hp,hd⟩ := h j (Nat.zero_le _)
  rw [hp]
  exact ⟨by apply Prod.ext <;> simp only [addPoint] <;> omega,hd⟩

theorem visible_copy (h : Pattern v T l) (hl : v.Legit) (hq : 0<l.length)
    (hu : U=T+(d+1)+tick (half l.length) i)
    (hc : Copy (run v.s U) f.toState) (hp : 0<tick (half l.length) k)
    (hf : HighwayFrom f.toState 0 (tick (half l.length) k)
      (vector f.toState 0 (tick (half l.length) k))) :
    Visible (boxed f) l d (tick (half l.length) k) := by
  let p := half l.length
  let P := tick p k
  have hh := reflect_motion hc hf
  have he (n : Nat) (hn : P≤n) := hc.exact hl hh hp (by omega) hq h.cycle hn
  constructor
  · have ht := cycle_iff_mass (v:=boxed f) hf hp (Nat.le_refl 0)
    rw [Nat.zero_add] at ht
    apply ht.mp
    intro n hn
    change lamp (boxed f) (n+P)=lamp (boxed f) n
    change P≤n at hn
    rw [he _ (by omega),he n hn,←Nat.add_assoc]
    exact (clock h).iterate (T:=U+n) (by omega) k
  intro j _
  have hm : U+(P+j)=T+(d+1+j)+2*p*(i+k) := by
    rw [Nat.mul_add]
    change U+(P+j)=T+(d+1+j)+(tick p i+P)
    change U=T+(d+1)+tick p i at hu
    omega
  change lamp (boxed f) (P+j)=_
  rw [he _ (by omega),hm]
  exact ((clock h).iterate (Nat.le_add_right T (d+1+j)) (i+k)).trans (h _)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.reflect_motion
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.visible_copy
