import FoldCapacity

/-!
# First circuit at a fixed observation horizon

This finite traversal returns the first reported displacement and
time when lengths up to the supplied cap are tried. It gives exactly
the primitive generator, not a possibly redundant power.
-/

namespace LangtonsAnt.FreshPieces.Fold

def lookup (B : Nat) (l : List Int) : Nat → Option (Point × Nat)
  | 0 => none
  | n+1 =>
    match lookup B l n with
    | some p => some p
    | none => Code.find B l (n+1)

variable {v w : Point} {P Q B n : Nat} {l : List Int}

theorem lookup_none : lookup B l n=none ↔ ∀ j, j≤n → Code.find B l j=none := by
  induction n with
  | zero =>
    refine ⟨fun _ j hj => ?_,fun _ => rfl⟩
    rw [show j=0 by omega]
    rfl
  | succ n ih =>
    rw [lookup]
    cases he : lookup B l n with
    | none =>
      refine ⟨?_,fun h => h _ (Nat.le_refl _)⟩
      intro h j hj
      by_cases hz : j=n+1
      · rw [hz];exact h
      exact ih.mp he j (by omega)
    | some p =>
      constructor
      · intro h;contradiction
      intro h
      have := ih.mpr (fun j hj => h j (by omega))
      rw [he] at this
      contradiction

theorem lookup_first (h : lookup B l n=some (v,P)) :
    ∃ j, j≤n ∧ Code.find B l j=some (v,P) ∧
      ∀ i, i<j → Code.find B l i=none := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [lookup] at h
    cases he : lookup B l n with
    | none =>
      rw [he] at h
      exact ⟨_,Nat.le_refl _,h,fun _ hi => lookup_none.mp he _ (by omega)⟩
    | some p =>
      rw [he] at h
      have hh := Option.some.inj h
      subst p
      obtain ⟨j,hj,hh⟩ := ih he
      exact ⟨j,by omega,hh⟩

theorem lookup_sound (h : lookup B l n=some (v,P)) :
    test v P l=true ∧ NoShorter (seed P l) P ∧ horizon v P l≤B ∧ v.1.toNat≤n := by
  obtain ⟨j,hj,hg,hfirst⟩ := lookup_first h
  rw [Code.find_eq] at hg
  have hv : j=v.1.toNat := by
    have hh := congrArg Prod.fst (circuit_iff.mp hg).2.2.2.1
    simp only at hh
    omega
  subst j
  obtain ⟨ht,hb⟩ := circuit_exact.mp hg
  refine ⟨ht,?_,hb,hj⟩
  intro T Q w hq hh
  have hs := (test_all_translations ht hq).mp hh
  obtain ⟨_,_,he,_⟩ := (test_shift_iff ht).mp hh
  rcases Nat.lt_trichotomy w.1.toNat v.1.toNat with hl|hl|hl
  · have hu := hfirst _ hl
    rw [Code.find_eq,circuit_exact.mpr ⟨hs,by rwa [←same_test_horizon ht hs]⟩] at hu
    contradiction
  · rw [hl,test_elapsed ht] at he
    omega
  have hu := test_elapsed_strict ht hl
  rw [he,test_elapsed ht] at hu
  omega

theorem lookup_iff :
    lookup B l n=some (v,P) ↔ test v P l=true ∧ NoShorter (seed P l) P ∧
      horizon v P l≤B ∧ v.1.toNat≤n := by
  refine ⟨lookup_sound,?_⟩
  rintro ⟨ht,hm,hb,hn⟩
  cases he : lookup B l n with
  | none =>
    have hh := lookup_none.mp he _ hn
    rw [Code.find_eq,(test_cutoff ht).mpr hb] at hh
    contradiction
  | some p =>
    obtain ⟨w,Q⟩ := p
    obtain ⟨hg,hg',_⟩ := lookup_sound he
    obtain ⟨rfl,rfl⟩ := primitive_unique ht hm hg hg'
    rfl

#print axioms lookup_none
#print axioms lookup_sound
#print axioms lookup_iff

end LangtonsAnt.FreshPieces.Fold
