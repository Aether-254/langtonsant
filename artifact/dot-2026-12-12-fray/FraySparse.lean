import FrayCharge
import WickerCaps

/-!
# Only polynomially many distinct woven payloads occur even as factors

The grammar may accept very long contexts, chosen separately for
each payload. The bound charges only the visible factor length.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
set_option maxHeartbeats 800000
variable {α : Type} {g : Grammar α} {n : Nat} {xs ys : List Bool} {m : Mark α}

def Sound (P : List Bool → Prop) := ∀ w, P w → Calyx.Real w

theorem observed {P : List Bool → Prop}
    (ok : Sound P) (h : Factor P xs) : Calyx.Real xs := by
  obtain ⟨a,b,t⟩ := h
  exact (Calyx.split_real (Calyx.split_real (ok _ t)).1).2

theorem physical_control (n : Nat) : Controls Calyx.Real n :=
  ⟨fun xs => (payload_good n xs).1,fun _ _ _ => chain_of_real⟩

theorem unique (ok : Sound g.spells)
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
  obtain ⟨s,z⟩ := both (physical_control n) a.fits (a.boundary b)
    (observed ok (a.cross b w)) (observed ok (b.cross a w.symm)) k d
  exact (divided a.small q s z).elim

theorem sparse (ok : Sound g.spells) {A : List (List Bool)}
    (h : A.Nodup) (p : ∀ x∈A, x.length=n ∧ Factor g.spells (payload n x)) :
    A.length≤g.weight*((144*n+32+1)^2*65536) := by
  have q (x : List Bool) : ∃ m, x∈A → Kept g (height n) (payload n x) m := by
    by_cases b : x∈A
    · obtain ⟨m,y⟩ := chooseMark (p x b).2 (H:=height n) (by unfold height;omega)
        (by rw [length];unfold height;omega)
      exact ⟨m,fun _ => y⟩
    exact ⟨⟨[],0,0,[],[]⟩,fun t => (b t).elim⟩
  let key (x) := Classical.choose (q x)
  have t (x) (a : x∈A) : Kept g (height n) (payload n x) (key x) :=
    Classical.choose_spec (q x) a
  have d : (A.map key).Nodup := by
    apply List.pairwise_map.mpr
    apply h.imp_of_mem
    intro x y a b ne e
    exact ne (unique ok (p _ a).1 (p _ b).1 (e ▸ t x a) (t y b))
  have sub : A.map key ⊆ deck g (144*n+32) := by
    intro m z
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp z
    exact (t x b).counted (length ..)
  have u := d.length_le_of_subset sub
  rwa [List.length_map,deck_size,Grammar.label_count] at u

theorem omitted (ok : Sound g.spells) :
    ∃ xs : List Bool, xs.length=reach g.weight ∧
      ¬Factor g.spells (payload (reach g.weight) xs) := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_le_of_lt (too_many g.weight).2
  rw [←binary_count]
  apply sparse ok (binary_unique _)
  intro x h
  have e := binary_mem.mp h
  exact ⟨e,Classical.byContradiction fun b => z ⟨x,e,b⟩⟩

#print axioms observed
#print axioms physical_control
#print axioms unique
#print axioms sparse
#print axioms omitted
end LangtonsAnt.Pigment.Wicker.Fray
