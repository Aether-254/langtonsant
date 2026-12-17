import WheelPhase

/-!
# An explicit list of at most 1 + 3P infinite words
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

def names (P : Nat) := Grid.cart modes (List.range P)

/-- No deduplication is performed. Membership concerns infinite words. -/
def catalogue (f : Nat → Bool) (P : Nat) :=
  silent :: (names P).map (fun u => view f u.1 u.2)

variable {w f : Nat → Bool} {P j : Nat} {m : Mode}

theorem in_names : (m,j) ∈ names P ↔ j<P := by
  rw [names,Grid.cart_mem,List.mem_range]
  have h : m ∈ modes := by cases m <;> simp [modes]
  simp [h]

theorem names_nodup (P : Nat) : (names P).Nodup :=
  Grid.cart_nodup (by simp [modes]) List.nodup_range

theorem in_catalogue : w ∈ catalogue f P ↔ w=silent ∨ ∃ m j, j<P ∧ w=view f m j := by
  rw [catalogue,List.mem_cons,List.mem_map]
  constructor
  · rintro (h|⟨⟨m,j⟩,hj,he⟩)
    · exact .inl h
    exact .inr ⟨m,j,in_names.mp hj,he.symm⟩
  rintro (h|⟨m,j,hj,he⟩)
  · exact .inl h
  exact .inr ⟨(m,j),in_names.mpr hj,he.symm⟩

theorem catalogue_length (f : Nat → Bool) (P : Nat) :
    (catalogue f P).length=3*P+1 := by
  rw [catalogue,List.length_cons,List.length_map,names,Grid.cart_length,List.length_range]
  rfl

theorem distinct
    (marked : ∀ m j, j<P → Nonempty (view f m j))
    (unique : ∀ m n j k, j<P → k<P → view f m j=view f n k → m=n ∧ j=k) :
    (catalogue f P).Nodup := by
  rw [catalogue,List.nodup_cons]
  constructor
  · intro h
    obtain ⟨⟨m,j⟩,hj,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := marked m j (in_names.mp hj)
    change view f m j=silent at he
    rw [he] at hi
    contradiction
  apply Grid.image _ (names_nodup _)
  rintro ⟨m,j⟩ hj ⟨n,k⟩ hk he
  obtain ⟨rfl,rfl⟩ := unique m n j k (in_names.mp hj) (in_names.mp hk) he
  rfl

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.in_names
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.names_nodup
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.in_catalogue
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.catalogue_length
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.distinct
