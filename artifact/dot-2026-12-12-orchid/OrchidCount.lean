import OrchidLanguage

/-!
# The exact two-state bridge recurrence
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 1000000

def count (d : Bool) : Nat → Nat
  | 0 => 1
  | n+1 => ((menu d (n+1)).map (fun t => count t.high (n+1-t.pairs))).sum
termination_by n => n
decreasing_by have := Tag.positive t;omega

theorem size (u d : Bool) (n : Nat) : (language u d n).length=count d n := by
  induction n using Nat.strongRecOn generalizing u d with
  | ind n ih =>
    cases n with
    | zero => rw [language,count];rfl
    | succ n =>
      rw [language,count,List.length_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      rw [List.length_map]
      exact ih _ (by have := t.positive;omega) _ _

theorem next_count (d : Bool) (n : Nat) :
    count d (n+1)=count true n+count false n+
      (if 3≤n+1 then count true (n+1-3) else 0)+
      (if 5≤n+1 then count true (n+1-5)+(if d then count true (n+1-5) else 0) else 0) := by
  rw [count]
  unfold menu
  cases d <;> split <;> split <;> simp [Tag.high,Tag.pairs,Nat.add_assoc]

theorem small (d : Bool) :
    count d 0=1 ∧ count d 1=2 ∧ count d 2=4 ∧ count d 3=9 ∧ count d 4=20 := by
  have a (b : Bool) : count b 0=1 := by rw [count]
  have b (s : Bool) : count s 1=2 := by rw [next_count];simp [a]
  have c (s : Bool) : count s 2=4 := by rw [next_count];simp [b]
  have e (s : Bool) : count s 3=9 := by rw [next_count];simp [a,c]
  have f (s : Bool) : count s 4=20 := by rw [next_count];simp [b,e]
  exact ⟨a d,b d,c d,e d,f d⟩

theorem recurrence (d : Bool) (n : Nat) :
    count d (n+5)=count true (n+4)+count false (n+4)+count true (n+2)+
      count true n+(if d then count true n else 0) := by
  rw [next_count,ite_eq_left (by omega : 3≤n+5),ite_eq_left (by omega : 5≤n+5),
    show n+5-3=n+2 by omega,show n+5-5=n by omega]
  ac_rfl

#print axioms size
#print axioms next_count
#print axioms small
#print axioms recurrence
end LangtonsAnt.Pigment.Orchid
