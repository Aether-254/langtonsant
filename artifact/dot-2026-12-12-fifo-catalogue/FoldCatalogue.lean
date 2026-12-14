import FoldLookup

/-!
# A finite period-free catalogue

The catalogue receives just the observation horizon. It tries the
short signatures and keeps each first successful return. The full
set of detectable tests is exactly the union of the recorded phase
orbits and their positive powers. Different short representatives
may record the same class; uniqueness here concerns the primitive
generator at each marked signature.
-/

namespace LangtonsAnt.FreshPieces.Fold

def catalogue (B : Nat) : List (List Int × Point × Nat) :=
  (starts B).filterMap (fun r => (lookup B r (capacity B)).map (r,·))

variable {v w : Point} {P Q B n : Nat} {l r : List Int}

theorem catalogue_iff : (l,v,P)∈catalogue B ↔
    l.length≤quota B ∧ test v P l=true ∧ NoShorter (seed P l) P ∧ horizon v P l≤B := by
  rw [catalogue,List.mem_filterMap]
  constructor
  · rintro ⟨r,hr,hh⟩
    obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ht,hm,hb,_⟩ := lookup_sound hp
    exact ⟨(starts_iff.mp hr).1,ht,hm,hb⟩
  rintro ⟨hl,ht,hm,hb⟩
  have hc := (test_cutoff ht).mpr hb
  have hu := lookup_iff.mpr ⟨ht,hm,hb,primitive_capacity ht hm hb⟩
  exact ⟨l,starts_iff.mpr ⟨hl,circuit_pool hc⟩,
    Option.map_eq_some_iff.mpr ⟨_,hu,rfl⟩⟩

theorem phase_symm (ht : test v P l=true) (hr : r∈orbit v P l) : l∈orbit v P r := by
  obtain ⟨i,hi,rfl⟩ := orbit_mem.mp hr
  by_cases hz : i=0
  · subst i
    exact orbit_mem.mpr ⟨0,hi,rfl⟩
  apply orbit_mem.mpr
  refine ⟨v.1.toNat-i,by omega,?_⟩
  rw [←climb_add,show i+(v.1.toNat-i)=v.1.toNat by omega,(test_winding ht).1]

theorem catalogue_primitive (ht : test v P l=true) (hm : NoShorter (seed P l) P)
    (hb : horizon v P l≤B) : ∃ r, (r,v,P)∈catalogue B ∧ l∈orbit v P r := by
  obtain ⟨r,hr,ho,hc⟩ := horizon_start ht hb
  have hu := phase_symm ht ho
  obtain ⟨i,_,rfl⟩ := orbit_mem.mp ho
  have hg := (test_climb ht i).1
  exact ⟨_,catalogue_iff.mpr ⟨(starts_iff.mp hr).1,hg,
    (test_elapsed_reference ht i).noShorter_iff.mp hm,(test_cutoff hg).mp hc⟩,hu⟩

theorem catalogue_exact :
    test v P l=true ∧ horizon v P l≤B ↔
    ∃ r w Q, (r,w,Q)∈catalogue B ∧ l∈orbit w Q r ∧ Multiple w Q v P := by
  constructor
  · rintro ⟨ht,hb⟩
    obtain ⟨w,Q,hg,hm,hp⟩ := primitive_generator ht
    rw [same_test_horizon ht hg] at hb
    obtain ⟨r,hr,ho⟩ := catalogue_primitive hg hm hb
    exact ⟨r,w,Q,hr,ho,hp⟩
  rintro ⟨r,w,Q,hr,ho,k,hk,rfl,rfl⟩
  obtain ⟨_,ht,_,hb⟩ := catalogue_iff.mp hr
  obtain ⟨i,_,rfl⟩ := orbit_mem.mp ho
  have hg := (test_climb ht i).1
  exact ⟨test_power hg hk,by rwa [horizon_power hg hk,horizon_phase ht]⟩

theorem catalogue_find :
    Code.find B l n=some (v,P) ↔
      n=v.1.toNat ∧ ∃ r w Q, (r,w,Q)∈catalogue B ∧ l∈orbit w Q r ∧ Multiple w Q v P := by
  rw [←catalogue_exact,Code.find_eq,←circuit_exact]
  constructor
  · intro h
    have hh := congrArg Prod.fst (circuit_iff.mp h).2.2.2.1
    simp only at hh
    have he : n=v.1.toNat := by omega
    exact ⟨he,by rwa [←he]⟩
  rintro ⟨rfl,h⟩
  exact h

#print axioms catalogue_iff
#print axioms phase_symm
#print axioms catalogue_primitive
#print axioms catalogue_exact
#print axioms catalogue_find

end LangtonsAnt.FreshPieces.Fold
