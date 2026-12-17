import MooringSplit

/-!
# Exact optimum over admissible split locations

For a positive total, a split into m stretches has m−1 distinct
strict interior cuts. Conversely, positive lengths summing to r
give those cuts via successive partial sums. Width zero is the
empty split only.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def Allowed (r m : Nat) := r=0 ∧ m=0 ∨ 0<m ∧ m≤r

theorem length_le (ds : List Nat) (h : ∀ t∈ds, 0<t) : ds.length≤ds.sum := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons t ds ih =>
    rw [List.length_cons,List.sum_cons]
    have a := h t List.mem_cons_self
    have b := ih (fun k g => h k (List.mem_cons_of_mem _ g))
    omega

theorem Split.valid {r m : Nat} {ds : List Nat} (h : Split r m ds) : Allowed r m := by
  obtain ⟨rfl,rfl,p⟩ := h
  cases ds with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons t ds => exact .inr ⟨Nat.succ_pos _,length_le _ p⟩

theorem minimum {r m : Nat} (a : Allowed r m) :
    (∃ ds, Split r m ds ∧ (ds.map fee).sum=tariff r m) ∧
    ∀ ds, Split r m ds → tariff r m≤(ds.map fee).sum := by
  constructor
  · rcases a with ⟨rfl,rfl⟩|⟨h,g⟩
    · exact ⟨[],by simp [Split],rfl⟩
    exact ⟨parts r m,part_split h g,part_fee h⟩
  intro ds v
  obtain ⟨rfl,rfl,_⟩ := v
  exact lower ds

theorem feasible {r m : Nat} : (∃ ds, Split r m ds) ↔ Allowed r m := by
  constructor
  · rintro ⟨_,h⟩
    exact h.valid
  intro a
  obtain ⟨ds,h,_⟩ := (minimum a).1
  exact ⟨ds,h⟩

theorem Line.equality (l : Line b d) (ds : List Nat) :
    b*ds.sum=(ds.map fee).sum + d*ds.length ↔ ∀ k∈ds, b*k=fee k+d := by
  induction ds with
  | nil => simp
  | cons t ds ih =>
    have p := l.support t
    have q := l.sum ds
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_add,Nat.mul_succ,
      List.forall_mem_cons,←ih]
    omega

#print axioms length_le
#print axioms Split.valid
#print axioms minimum
#print axioms feasible
#print axioms Line.equality
end LangtonsAnt.Foreland.Mooring
