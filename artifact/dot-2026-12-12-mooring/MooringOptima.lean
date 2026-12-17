import MooringMinimum

/-!
# Characterization of all optimal splits

The balanced split minimizes the arithmetic bill, but need not
be the unique minimizer. Equality holds exactly when all pieces
have the same supporting line.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem contact (r m : Nat) (h : 0<m) :
    ∃ b d, Line b d ∧ b*r=tariff r m + d*m := by
  obtain ⟨b,d,l,x,y⟩ := tangent (r/m)
  have eq := (l.equality (parts r m)).mpr (by
    intro k g
    rcases either_size g with rfl|rfl
    · exact x
    exact y)
  obtain ⟨p,q⟩ := part_lengths (r:=r) h
  rw [p,q,part_fee h] at eq
  exact ⟨b,d,l,eq⟩

theorem exact_iff (ds : List Nat) :
    (ds.map fee).sum=tariff ds.sum ds.length ↔
    ∃ b d, Line b d ∧ ∀ k∈ds, b*k=fee k+d := by
  constructor
  · intro e
    by_cases h : 0<ds.length
    · obtain ⟨b,d,l,z⟩ := contact ds.sum ds.length h
      rw [←e] at z
      exact ⟨b,d,l,(l.equality ds).mp z⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : ds.length=0)]
    exact ⟨_,_,.one,by simp⟩
  rintro ⟨b,d,l,y⟩
  exact tight l ds y

theorem optimal_iff {r m : Nat} {ds : List Nat} (g : Split r m ds) :
    (∀ ys, Split r m ys → (ds.map fee).sum≤(ys.map fee).sum) ↔
    ∃ b d, Line b d ∧ ∀ k∈ds, b*k=fee k+d := by
  obtain ⟨⟨ys,h,p⟩,z⟩ := minimum g.valid
  have w := z ds g
  rw [←exact_iff,g.1,g.2.1]
  constructor
  · intro t
    have k := t ys h
    omega
  intro t vs v
  rw [t]
  exact z vs v

#print axioms contact
#print axioms exact_iff
#print axioms optimal_iff
end LangtonsAnt.Foreland.Mooring
