import HammingDomino
import HammingCatalogue
import HammingReduce

/-!
# Exact radius-one occupancy

The orbit visits any Hamming sphere of radius one at most twice.
A radius-one ball thus has at most three visits, attained by any
three consecutive snapshots around the middle board.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

def Shell (c : Board) (s : State) : Prop := ∃ p, s.board = flip c p

variable {s t : State} {c : Board} {p q : Point}

theorem zero_ball : Ball c 0 s ↔ s.board = c := by
  constructor
  · rintro ⟨xs,hl,hc⟩
    have he := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst xs
    funext p
    exact Classical.byContradiction fun h => List.not_mem_nil (hc p h)
  · intro he
    exact ⟨[],Nat.le_refl _,fun _ h => (h (congrFun he _)).elim⟩

theorem one_ball : Ball c 1 s ↔ Ball c 0 s ∨ Shell c s := by
  rw [zero_ball]
  constructor
  · rintro ⟨xs,hl,hc⟩
    by_cases he : s.board = c
    · exact Or.inl he
    · have hd : ∃ p, s.board p ≠ c p := by
        apply Classical.byContradiction
        intro hn
        exact he (funext fun p => Classical.byContradiction fun h => hn ⟨p,h⟩)
      obtain ⟨p,hp⟩ := hd
      have hm : Ball (flip c p) 0 s := shrink (k := 0) ⟨xs,hl,hc⟩ hp
      exact Or.inr ⟨p,zero_ball.mp hm⟩
  · rintro (he | ⟨p,he⟩)
    · exact ⟨[],by simp,fun _ h => (h (congrFun he _)).elim⟩
    · refine ⟨[p],Nat.le_refl _,?_⟩
      intro q hq
      by_cases h : q = p
      · simp [h]
      · exact (hq ((congrFun he q).trans (flip_other _ h))).elim

theorem shell_twin {i j : Nat} (hij : i ≠ j)
    (hi : (run s i).board = flip c p) (hj : (run s j).board = flip c q) :
    Twin (run s i) (run s j) p q := by
  have hn : p ≠ q := by
    intro he
    exact hij (board_injective s (by rw [hi,hj,he]))
  constructor
  · exact hn
  · rw [hi,hj,flip_same,flip_other _ hn]
    cases c p <;> decide
  · rw [hi,hj,flip_same,flip_other _ (Ne.symm hn)]
    cases c q <;> decide
  · intro z hz
    by_cases hp : z = p
    · simp [hp]
    by_cases hq : z = q
    · simp [hq]
    rw [hi,hj,flip_other _ hp,flip_other _ hq] at hz
    exact (hz rfl).elim

theorem shell_two (c : Board) (s : State) (n : Nat) : count (Shell c) s n ≤ 2 := by
  let ts := slots (Shell c) s n
  have hd : ts.Nodup := List.nodup_range.filter _
  have hh (i : Nat) (hi : i ∈ ts) : Shell c (run s i) := (mem_slots.mp hi).2
  change ts.length ≤ 2
  clear_value ts
  cases ts with
  | nil => simp
  | cons i ts =>
    cases ts with
    | nil => simp
    | cons j ts =>
      cases ts with
      | nil => simp
      | cons k ts =>
        obtain ⟨p,hp⟩ := hh i (by simp)
        obtain ⟨q,hq⟩ := hh j (by simp)
        obtain ⟨r,hr⟩ := hh k (by simp)
        simp only [List.nodup_cons,List.mem_cons,not_or] at hd
        have hx := twin_domino (shell_twin hd.1.1 hp hq)
        have hy := twin_domino (shell_twin hd.1.2.1 hp hr)
        have hz := twin_domino (shell_twin hd.2.1.1 hq hr)
        unfold Domino at hx hy hz
        have hxy : weight p % 2 ≠ weight q % 2 := by unfold weight;omega
        have hxz : weight p % 2 ≠ weight r % 2 := by unfold weight;omega
        have hyz : weight q % 2 ≠ weight r % 2 := by unfold weight;omega
        omega

theorem at_most_once (c : Board) (s : State) (n : Nat) : count (Ball c 0) s n ≤ 1 := by
  rw [count_split c 0 0,zero_remote,Nat.add_zero]
  simpa only [localBound,Nat.pow_zero] using local_count c 0 0 s n

theorem one_three (c : Board) (s : State) (n : Nat) : count (Ball c 1) s n ≤ 3 := by
  have hs : count (Ball c 1) s n ≤ count (Ball c 0) s n + count (Shell c) s n := by
    induction n with
    | zero => simp [count,slots]
    | succ n ih =>
      rw [count_step,count_step,count_step]
      have := one_ball (s := run s n) (c := c)
      split <;> split <;> split <;> first | omega | grind
  have := shell_two c s n
  have := at_most_once c s n
  omega

theorem three_sharp (s : State) : count (Ball (run s 1).board 1) s 3 = 3 := by
  let c := (run s 1).board
  have h₀ : Ball c 1 (run s 0) := one_ball.mpr (Or.inr ⟨s.pos,(flip_twice _ _).symm⟩)
  have h₁ : Ball c 1 (run s 1) := one_ball.mpr (Or.inl (zero_ball.mpr rfl))
  have h₂ : Ball c 1 (run s 2) := one_ball.mpr (Or.inr ⟨(run s 1).pos,rfl⟩)
  change count (Ball c 1) s (2+1) = _
  rw [count_step,count_step,count_step,ite_eq_left h₀,ite_eq_left h₁,ite_eq_left h₂]
  simp [count,slots]

end LangtonsAnt.Hamming
