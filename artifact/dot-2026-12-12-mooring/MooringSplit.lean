import MooringEnvelope

/-!
# The balanced integer split

When 0<m≤r use m nonempty consecutive stretches. For r=m=0
use no stretches. Counts outside these ranges cannot be the
lengths of a split into positive stretches.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def parts (r m : Nat) : List Nat :=
  List.replicate (m-r%m) (r/m) ++ List.replicate (r%m) (r/m+1)

def Split (r m : Nat) (ds : List Nat) : Prop :=
  ds.sum=r ∧ ds.length=m ∧ ∀ k∈ds, 0<k

theorem part_lengths {r m : Nat} (h : 0<m) :
    (parts r m).length=m ∧ (parts r m).sum=r := by
  have h₀ := Nat.mod_lt r h
  unfold parts
  constructor
  · simp only [List.length_append,List.length_replicate]
    omega
  have sizes (a b : Nat) : (List.replicate a b).sum=a*b := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [List.sum_append,sizes,sizes,Nat.mul_succ,←Nat.add_assoc,←Nat.add_mul,
    show m-r%m+r%m=m by omega,Nat.add_comm,Nat.mod_add_div]

theorem either_size {r m k : Nat} (t : k∈parts r m) : k=r/m ∨ k=r/m+1 := by
  rcases List.mem_append.mp t with h|h
  · exact .inl (List.mem_replicate.mp h).2
  exact .inr (List.mem_replicate.mp h).2

theorem part_split {r m : Nat} (h : 0<m) (w : m≤r) :
    Split r m (parts r m) := by
  obtain ⟨l,v⟩ := part_lengths (r:=r) h
  have a : 1≤r/m := (Nat.le_div_iff_mul_le h).mpr (by simpa using w)
  refine ⟨v,l,?_⟩
  intro k t
  have z := either_size t
  omega

theorem part_fee {r m : Nat} (h : 0<m) : ((parts r m).map fee).sum=tariff r m := by
  obtain ⟨b,d,l,x,y⟩ := tangent (r/m)
  have w := tight l (parts r m) (fun k g => by
    rcases either_size g with rfl|rfl
    · exact x
    exact y)
  obtain ⟨p,q⟩ := part_lengths (r:=r) h
  rwa [p,q] at w

#print axioms part_lengths
#print axioms either_size
#print axioms part_split
#print axioms part_fee
end LangtonsAnt.Foreland.Mooring
