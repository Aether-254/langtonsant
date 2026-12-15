import FrayMark
import WickerRigid
import WickerSize

/-!
# A charge bound independent of both surrounding lengths
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
set_option maxHeartbeats 800000
variable {α : Type} {g : Grammar α} {m : Mark α} {n : Nat} {xs ys : List Bool}

theorem same (p : Controls (Factor g.spells) n)
    (u : xs.length=n) (v : ys.length=n)
    (a : Kept g (height n) (payload n xs) m)
    (b : Kept g (height n) (payload n ys) m) : xs=ys := by
  apply bit_ext (u.trans v.symm)
  intro j t
  have f := a.fits
  rw [length] at f
  obtain ⟨i,k,r,q⟩ := address (u ▸ t) a.big f
  by_cases e : bit xs j=bit ys j
  · exact e
  have d : again n xs i≠again n ys i := by unfold again;rw [r];exact e
  have w : (payload n xs).length=(payload n ys).length := by rw [length,length]
  obtain ⟨s,z⟩ := both p a.fits (a.boundary b) (a.cross b w) (b.cross a w.symm) k d
  exact (divided a.small q s z).elim

theorem lower (p : Controls (Factor g.spells) n) :
    2^n≤g.weight*((144*n+32+1)^2*65536) := by
  have q (x) := chooseMark (p.permits x) (H:=height n) (by unfold height;omega)
    (by rw [length];unfold height;omega)
  let key (x) := Classical.choose (q x)
  have t (x) : Kept g (height n) (payload n x) (key x) := Classical.choose_spec (q x)
  have d : ((binary n).map key).Nodup := by
    apply List.pairwise_map.mpr
    apply (binary_unique n).imp_of_mem
    intro x y a b ne e
    exact ne (same p (binary_mem.mp a) (binary_mem.mp b) (e ▸ t x) (t y))
  have sub : (binary n).map key ⊆ deck g (144*n+32) := by
    intro m z
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp z
    exact (t x).counted (length ..)
  have u := d.length_le_of_subset sub
  rwa [List.length_map,binary_count,deck_size,Grammar.label_count] at u

theorem fails (g : Grammar α) : ¬Controls (Factor g.spells) (reach g.weight) :=
  fun p => Nat.not_lt_of_le (lower p) (too_many _).2

#print axioms same
#print axioms lower
#print axioms fails
end LangtonsAnt.Pigment.Wicker.Fray
