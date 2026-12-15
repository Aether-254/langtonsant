import OrchidSweep
import OrchidSway
import OrchidDip

/-!
# A uniquely decodable grammar of simple eastward bridges

The Boolean state d certifies two open previous columns if true,
one if false. The dip may be emitted only in the two-column state.
Every transition exits facing east at the next new column.
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 1000000
variable {u d v e : Bool} {xs : List Bool} {t : Tag} {n : Nat}

theorem wider (a : Bridge u false v e xs) (d : Bool) : Bridge u d v e xs := by
  intro p
  have lift (q : Point) : Free u false p q → Free u d p q := by
    unfold Free
    cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · exact id
    rintro (h|⟨l,w⟩)
    · exact Or.inl h
    exact Or.inr ⟨by omega,w⟩
  obtain ⟨w,b,h,j,r⟩ := a p
  exact ⟨w,fun q l => lift _ (b q l),h,j,fun q l => ⟨lift q (r q l).1,(r q l).2⟩⟩

theorem Tag.bridge (a : t.allowed d) (u : Bool) :
    Bridge u d (t.next u) t.high (t.glyph u) := by
  cases t with
  | straight => exact Orchid.straight _ _
  | switch => exact reverse _ _
  | sweep => exact wider (Orchid.sweep _) _
  | sway => exact wider (Orchid.sway _) _
  | dip =>
    have e := a rfl
    rw [e]
    exact Orchid.dip _

def menu (d : Bool) (n : Nat) : List Tag :=
  [.straight,.switch] ++
    (if 3≤n then [.sweep] else []) ++
    (if 5≤n then [.sway] ++ (if d then [.dip] else []) else [])

theorem included (h : t∈menu d (n+1)) : t.allowed d ∧ t.pairs≤n+1 := by
  unfold menu at h
  cases d <;> split at h <;> split at h <;> cases t <;>
    simp [Tag.allowed,Tag.pairs] at h ⊢ <;> omega

theorem menu_unique (d : Bool) (n : Nat) : (menu d n).Nodup := by
  unfold menu
  cases d <;> split <;> split <;> simp

def language (u d : Bool) : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    (menu d (n+1)).flatMap fun t =>
      (language (t.next u) t.high (n+1-t.pairs)).map fun xs => t.glyph u++xs
termination_by n => n
decreasing_by have := Tag.positive t;omega

theorem valid (h : xs∈language u d n) : xs.length=2*n ∧ Admissible u d xs := by
  induction n using Nat.strongRecOn generalizing u d xs with
  | ind n ih =>
    cases n with
    | zero =>
      rw [language,List.mem_singleton] at h
      subst xs
      exact ⟨rfl,fun p => ⟨List.nodup_nil,by simp [walk]⟩⟩
    | succ n =>
      rw [language,List.mem_flatMap] at h
      obtain ⟨a,m,w⟩ := h
      obtain ⟨ys,g,rfl⟩ := List.mem_map.mp w
      obtain ⟨b,l⟩ := included m
      obtain ⟨c,v⟩ := ih _ (by have := a.positive;omega) g
      refine ⟨?_,prepend (a.bridge b u) v⟩
      rw [List.length_append,Tag.length,c]
      omega

theorem unique (u d : Bool) (n : Nat) : (language u d n).Nodup := by
  induction n using Nat.strongRecOn generalizing u d with
  | ind n ih =>
    cases n with
    | zero => rw [language];simp
    | succ n =>
      rw [language]
      apply List.pairwise_flatMap.mpr
      constructor
      · intro t _
        apply (ih _ (by have := t.positive;omega) _ _).map
        intro a b e w
        exact e (List.append_cancel_left w)
      apply (menu_unique d (n+1)).imp
      intro a b e x h y g z
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      exact e (Tag.decode z).1

#print axioms wider
#print axioms Tag.bridge
#print axioms included
#print axioms valid
#print axioms unique
end LangtonsAnt.Pigment.Orchid
