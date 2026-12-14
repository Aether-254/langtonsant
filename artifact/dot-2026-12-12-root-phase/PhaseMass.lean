import PhaseBand

/-!
# Occupation of lists, partitioned by the four parity classes

Lists may repeat points. Their length is a budget; the occupation of
the list counts each query time only once.
-/

namespace LangtonsAnt.RangePower.Root.Phase
open Mouth (tally tally_step tally_le tally_mono)
noncomputable section
open scoped Classical

def inside (xs : List Point) := tally (fun p => p ∈ xs)

def outside (xs : List Point) := tally (fun p => p ∉ xs)

def part (C : Hue) (xs : List Point) := xs.filter (fun p => decide (hue p=C))

def total (f : Hue → Nat) :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

theorem complement (xs : List Point) (s : State) (n : Nat) :
    inside xs s n + outside xs s n=n := by
  unfold inside outside
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have := ih (step s)
    rw [tally_step,tally_step]
    by_cases h : s.pos ∈ xs <;> simp only [h,↓reduceIte,not_true_eq_false,not_false_eq_true] <;> omega

theorem part_lengths (xs : List Point) :
    total (fun C => (part C xs).length)=xs.length := by
  unfold total part
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,b,hp⟩ : ∃ a b, hue p=(a,b) := ⟨_,_,rfl⟩
    dsimp only at ih
    cases a <;> cases b <;> simp [hp] <;> omega

theorem part_inside (xs : List Point) (s : State) (n : Nat) :
    total (fun C => inside (part C xs) s n)=inside xs s n := by
  unfold total inside
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have := ih (step s)
    simp only [tally_step]
    obtain ⟨a,b,hp⟩ : ∃ a b, hue s.pos=(a,b) := ⟨_,_,rfl⟩
    cases a <;> cases b <;> by_cases h : s.pos ∈ xs <;>
      simp only [part,List.mem_filter,h,decide_eq_true_eq,hp,Prod.mk.injEq,
        Bool.false_eq_true,Bool.true_eq_false,and_self,
        and_true,and_false,↓reduceIte] at * <;> omega

theorem part_bound (C : Hue) (xs : List Point) (s : State) (n : Nat) :
    4*inside (part C xs) s n ≤ n+3 := by
  have hh : inside (part C xs) s n ≤ freq C s n :=
    tally_mono (f:=fun p => p ∈ part C xs) (g:=fun p => hue p=C)
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) s n
  exact Nat.le_trans (Nat.mul_le_mul_left 4 hh) (class_cap C s n)

variable {A B K n : Nat} {s : State}

theorem list_bound (h : ∀ p, 4*A*visits s n p ≤ B*n+K) (xs : List Point) :
    4*A*inside xs s n ≤ xs.length*(B*n+K) := by
  induction xs with
  | nil =>
    have hz : inside [] s n=0 :=
      Mouth.tally_empty (f:=fun p => p ∈ ([] : List Point)) (by simp) _ _
    simp [hz]
  | cons p xs ih =>
    have hu : inside (p::xs) s n ≤ inside xs s n + visits s n p := by
      unfold visits
      rw [Mouth.visits_eq]
      exact tally_le (fun _ he => (List.mem_cons.mp he).symm) _ _
    have hh := Nat.mul_le_mul_left (4*A) hu
    rw [Nat.mul_add] at hh
    rw [List.length_cons,Nat.succ_mul xs.length]
    have := h p
    omega

end
end LangtonsAnt.RangePower.Root.Phase
