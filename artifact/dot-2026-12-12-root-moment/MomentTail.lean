import MomentTimes

/-!
# The number of long gaps

A list with no gap longer than 4w contains at most 2·9^w+1
hits. Split into runs at long gaps, keeping the leading run
explicit so that no double counting at a cut is needed.
-/

namespace LangtonsAnt.RangePower.Root.Shift.Return

def short (w : Nat) (xs : List Nat) := ∀ d ∈ gaps xs, d≤4*w

def tails (w : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => (if 4*w<d then 1 else 0) + tails w ds

variable {s : State} {p : Point} {xs : List Nat} {i j m w : Nat}

theorem cover (h : short w (i::xs)) (hi : i≤j)
    (he : ∃ k ∈ i::xs, j≤k) : ∃ k ∈ i::xs, j≤k ∧ k≤j+4*w := by
  induction xs generalizing i with
  | nil => simp at he; exact ⟨i,List.mem_cons_self,he,by omega⟩
  | cons k xs ih =>
    by_cases hh : j≤i
    · exact ⟨i,List.mem_cons_self,hh,by omega⟩
    by_cases ht : j≤k
    · have hl := h (k-i) (by simp [gaps])
      exact ⟨k,by simp,ht,by omega⟩
    have hu : short w (k::xs) :=
      fun d hd => h _ (by rw [gaps];exact List.mem_cons_of_mem _ hd)
    have hk : ∃ u ∈ k::xs, j≤u := by
      obtain ⟨u,hm,hl⟩ := he
      rcases List.mem_cons.mp hm with rfl|hm
      · omega
      exact ⟨u,hm,hl⟩
    obtain ⟨u,hm,hl⟩ := ih hu (by omega) hk
    exact ⟨u,List.mem_cons_of_mem _ hm,hl⟩

theorem Hits.dense (h : Hits s p (i::xs)) (hh : short w (i::xs)) :
    (i::xs).length ≤ 2*9^w+1 := by
  obtain ⟨m,hm,ht⟩ : ∃ m ∈ i::xs, ∀ k ∈ i::xs, k≤m := by
    cases he : (i::xs).max? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.max?_eq_none_iff.mp he))
    | some m => exact ⟨m,List.max?_eq_some_iff.mp he⟩
  have hu : Meets (run s i) (m-i+1) p (2*(2*w)+1) := by
    intro j hj
    have hl := h.before hm
    obtain ⟨k,hk,h₁,h₂⟩ := cover hh (Nat.le_add_right i j) ⟨m,hm,by omega⟩
    exact ⟨k-i,by omega,by omega,by rw [←run_add,Nat.add_sub_of_le (by omega : i≤k),h.at_site _ hk]⟩
  have hv := occupied _ _ _ hu
  rw [price,Nat.pow_mul] at hv
  exact Nat.le_trans (h.count ht) hv

theorem Hits.initial (h : Hits s p (i::xs)) (w : Nat) :
    ∃ ys, Hits s p (i::ys) ∧ short w (i::ys) ∧
      xs.length ≤ ys.length + (2*9^w+1)*tails w (gaps (i::xs)) := by
  induction xs generalizing i with
  | nil => exact ⟨[],h,by simp [short,gaps],by simp⟩
  | cons j xs ih =>
    obtain ⟨ys,hy,hs,he⟩ := ih h.rest
    rw [gaps,tails]
    by_cases ht : 4*w < j-i
    · have hv := hy.dense hs
      refine ⟨[],⟨by simp,by simpa using h.first⟩,by simp [short,gaps],?_⟩
      rw [ite_eq_left ht,Nat.mul_add,Nat.mul_one]
      simp only [List.length_cons,List.length_nil] at hv ⊢
      omega
    · refine ⟨j::ys,hy.extend h.first h.lt,?_,?_⟩
      · intro d hd
        rw [gaps] at hd
        rcases List.mem_cons.mp hd with rfl|hd'
        · omega
        · exact hs d hd'
      · rw [ite_eq_right ht,Nat.zero_add,List.length_cons,List.length_cons]
        omega

theorem Hits.tail_bound (h : Hits s p xs) (w : Nat) :
    xs.length ≤ (2*9^w+1)*(tails w (gaps xs)+1) := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons i xs =>
    obtain ⟨ys,hy,hs,he⟩ := h.initial w
    have ht := hy.dense hs
    rw [Nat.mul_add,Nat.mul_one]
    simp only [List.length_cons] at ht ⊢
    omega

end LangtonsAnt.RangePower.Root.Shift.Return
