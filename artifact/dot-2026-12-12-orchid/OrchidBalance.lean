import OrchidLanguage

/-!
# Balanced bridges, including arbitrary choice of the last odd read
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 1000000
variable {u d : Bool} {xs : List Bool} {n : Nat}

theorem Tag.balanced (t : Tag) (u : Bool) : (t.glyph u).count true=t.pairs := by
  cases t <;> cases u <;> rfl

theorem balance (h : xs∈language u d n) :
    xs.count true=n ∧ ∀ b : Bool, Admissible u d (xs++[b]) := by
  induction n using Nat.strongRecOn generalizing u d xs with
  | ind n ih =>
    cases n with
    | zero =>
      rw [language,List.mem_singleton] at h
      subst xs
      refine ⟨rfl,?_⟩
      intro b p
      simp [walk,Free]
    | succ n =>
      rw [language,List.mem_flatMap] at h
      obtain ⟨a,m,w⟩ := h
      obtain ⟨ys,g,rfl⟩ := List.mem_map.mp w
      obtain ⟨b,l⟩ := included m
      obtain ⟨c,v⟩ := ih _ (by have := a.positive;omega) g
      constructor
      · rw [List.count_append,Tag.balanced,c]
        omega
      intro bit
      rw [List.append_assoc]
      exact prepend (a.bridge b u) (v bit)

def extend (u d : Bool) (n : Nat) (b : Bool) : List (List Bool) :=
  (language u d n).map (fun xs => xs++[b])

theorem extended {b : Bool} (h : xs∈extend u d n b) :
    xs.length=2*n+1 ∧ Admissible u d xs ∧ xs.count true=n+(if b then 1 else 0) := by
  obtain ⟨ys,v,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,t⟩ := balance v
  refine ⟨by simp [(valid v).1],t b,?_⟩
  cases b <;> simp [List.count_append,c]

theorem extend_length (u d : Bool) (n : Nat) (b : Bool) :
    (extend u d n b).length=(language u d n).length := List.length_map _

theorem extend_unique (u d b : Bool) (n : Nat) : (extend u d n b).Nodup := by
  apply (unique _ _ _).map
  intro x y e g
  exact e (List.append_inj_left' g rfl)

theorem both (u d : Bool) (n : Nat) :
    (extend u d n false++extend u d n true).Nodup := by
  refine List.nodup_append.mpr ⟨extend_unique _ _ _ _,extend_unique _ _ _ _,?_⟩
  intro x a y b e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
  cases List.append_inj_right' e rfl

#print axioms Tag.balanced
#print axioms balance
#print axioms extended
#print axioms both
end LangtonsAnt.Pigment.Orchid
