import PassageClosedKeys

/-!
# Finite time budgets for normalized crossing records

At level j a key has j+1 eastward entries. The catalogue contains precisely
the normalized keys with successive entry-height differences in the supplied
intervals. The time allowed at level j is proportional to the size bound of
that shelf, *not* a uniform diameter for all entries.
-/
namespace LangtonsAnt.FinitePassage
namespace Catalogue
open EastExcursionReplay DiagonalStrip

def normalized (w : List Int) : List Int := w.map fun h => h - w.headD 0

def shape (s : State) (X : Int) (t : Nat) : List Int := normalized (stack X s t)

theorem normalized_cons (a b : Int) (w : List Int) :
    normalized (a :: b :: w) = 0 :: (normalized (b :: w)).map (fun z => z + (b-a)) := by
  unfold normalized
  rw [List.map_map]
  simp only [List.headD_cons,List.map_cons,Int.sub_self,Int.zero_add,Function.comp_apply]
  congr 2
  apply congrArg (fun f : Int → Int => w.map f)
  funext z
  simp only [Function.comp_apply]
  omega

/-- An upper bound for the number of level-j keys. -/
def capacity (k j : Nat) : Nat := (2*(k*k)+1)^(2^j-1)

def deadline (k j : Nat) : Nat := k*k*capacity k j

theorem capacity_zero (k : Nat) : capacity k 0 = 1 := by simp [capacity]

theorem capacity_pos (k j : Nat) : 0 < capacity k j :=
  Nat.pow_pos (by omega)

theorem capacity_step (k j : Nat) :
    capacity k (j+1) = (2*(k*k)+1)*capacity k j*capacity k j := by
  unfold capacity
  have hp : 0 < 2^j := Nat.pow_pos (by decide)
  rw [show 2^(j+1)-1 = 1+(2^j-1)+(2^j-1) by rw [Nat.pow_succ];omega,
    Nat.pow_add,Nat.pow_add,Nat.pow_one]

theorem capacity_mono (k : Nat) {i j : Nat} (h : i ≤ j) : capacity k i ≤ capacity k j := by
  unfold capacity
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _

def shelf (k : Nat) : Nat → List (List Int)
  | 0 => [[0]]
  | j+1 => (shelf k j).flatMap fun w =>
      (letters (deadline k j)).map fun d => 0 :: w.map (fun z => z+d)

theorem shelf_ne_nil {k j : Nat} {w : List Int} (hw : w ∈ shelf k j) : w ≠ [] := by
  cases j with
  | zero => simp [shelf] at hw; simp [hw]
  | succ j =>
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    simp

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (L : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ L) : (xs.flatMap f).length ≤ L*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem shelf_length (k j : Nat) : (shelf k j).length ≤ capacity k j := by
  induction j with
  | zero => simp [shelf,capacity_zero]
  | succ j ih =>
    rw [shelf,capacity_step]
    have hp := capacity_pos k j
    refine Nat.le_trans (flat_length _ _ ((2*(k*k)+1)*capacity k j) ?_)
      (Nat.mul_le_mul_left _ ih)
    intro w _
    simp only [letters,List.length_map,List.length_range,deadline,Nat.add_mul,
      Nat.one_mul,Nat.mul_assoc]
    omega

def library (k : Nat) : List (List Int) := (List.range k).flatMap (shelf k)

theorem library_ne_nil {k : Nat} {w : List Int} (hw : w ∈ library k) : w ≠ [] := by
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hw
  exact shelf_ne_nil hm

theorem library_length (k : Nat) : (library k).length ≤ k*capacity k (k-1) := by
  rw [Nat.mul_comm]
  have h := flat_length (List.range k) (shelf k) (capacity k (k-1))
    (fun j hj => Nat.le_trans (shelf_length k j)
      (capacity_mono k (by have := List.mem_range.mp hj;omega)))
  simpa only [library,List.length_range] using h

/-- Number of instants before N at which this cut occupies any slot in F. -/
def fee (s : State) (X : Int) (F : List (List Int)) : Nat → Nat
  | 0 => 0
  | n+1 => fee s X F n + if shape s X n ∈ F then 1 else 0

theorem fee_mono (s : State) (X : Int) (F : List (List Int)) {t N : Nat} (h : t ≤ N) :
    fee s X F t ≤ fee s X F N := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [fee];omega

theorem fee_segment {s : State} {X : Int} {F : List (List Int)} {a b : Nat}
    (hab : a ≤ b) (h : ∀ t, a ≤ t → t < b → shape s X t ∈ F) : b-a ≤ fee s X F b := by
  induction hab with
  | refl => omega
  | @step j hj ih =>
    have hp := ih (fun t ht hu => h t ht (by omega))
    rw [fee,ite_eq_left (h j hj (by omega))]
    omega

/-- The last stack push persists without change until the observation. -/
private theorem last_entry {s : State} {X b : Int} {n : Nat} {w : List Int}
    (h : stack X s n = b :: w) : ∃ a ≤ n, weight (run s a).pos = b ∧
      ∀ t, a ≤ t → t ≤ n → stack X s t = b :: w := by
  induction n with
  | zero => simp [stack] at h
  | succ n ih =>
    have hh := h
    rw [stack] at h
    split at h
    · exact ⟨n+1,Nat.le_refl _,(List.cons.inj h).1,
        fun t ht hu => by rw [show t = n+1 by omega];exact hh⟩
    · obtain ⟨a,ha,hb,hc⟩ := ih h
      refine ⟨a,by omega,hb,?_⟩
      intro t ht hu
      by_cases h' : t = n+1
      · rw [h'];exact hh
      · exact hc t ht (by omega)

private theorem weight_change (s : State) (i j : Nat) (h : i ≤ j) :
    -(j-i : Int) ≤ weight (run s j).pos - weight (run s i).pos ∧
    weight (run s j).pos - weight (run s i).pos ≤ (j-i : Int) := by
  induction h with
  | refl => omega
  | @step j hj ih =>
    have hs : weight (run s j).pos - 1 ≤ weight (run s (j+1)).pos ∧
        weight (run s (j+1)).pos ≤ weight (run s j).pos + 1 := by
      change _ ≤ weight (move (run s j).pos (run s (j+1)).dir) ∧
        weight (move (run s j).pos (run s (j+1)).dir) ≤ _
      cases (run s (j+1)).dir <;> simp [move,weight] <;> omega
    rw [show j.succ = j+1 by rfl]
    omega


/-- All stacks of length at most k fit in the library unless some shelf
has already consumed its full time quota. -/
theorem short_valid {s : State} {X : Int} {k n N : Nat} (hn : n ≤ N)
    (hf : ∀ j < k, fee s X (shelf k j) N < deadline k j)
    (hs : (stack X s n).length ≤ k) :
    stack X s n = [] ∨ ∃ j < k, (stack X s n).length = j+1 ∧ shape s X n ∈ shelf k j := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have hm := stack_mono s X (Nat.le_succ n)
    have hh := ih (by omega) (Nat.le_trans hm hs)
    unfold shape
    rw [stack]
    split
    · rename_i hp
      rw [stack,ite_eq_left hp,List.length_cons] at hs
      right
      rcases hh with he | ⟨j,hj,hL,hF⟩
      · refine ⟨0,by omega,by rw [he];rfl,?_⟩
        simp [he,normalized,shelf]
      · refine ⟨j+1,by omega,by rw [List.length_cons,hL],?_⟩
        cases he : stack X s n with
        | nil => simp [he] at hL
        | cons b w =>
          unfold shape at hF
          rw [he] at hF
          obtain ⟨a,ha,hb,hc⟩ := last_entry he
          have hl := fee_segment (s := s) (X := X) (F := shelf k j)
            (show a ≤ n+1 by omega) (fun t ht hu => by
              unfold shape
              rw [hc t ht (by omega)]
              exact hF)
          have hf' := Nat.le_trans hl (fee_mono s X (shelf k j) hn)
          have hd := hf j hj
          have hw := weight_change s a (n+1) (by omega)
          rw [normalized_cons,shelf]
          refine List.mem_flatMap.mpr ⟨_,hF,List.mem_map.mpr ⟨b-height s n,?_,rfl⟩⟩
          unfold height
          refine List.mem_map.mpr ⟨(b-weight (run s (n+1)).pos+deadline k j).toNat,
            List.mem_range.mpr ?_,?_⟩ <;> omega
    · exact hh

end Catalogue
end LangtonsAnt.FinitePassage
