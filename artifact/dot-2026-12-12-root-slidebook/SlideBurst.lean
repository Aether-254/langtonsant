import SlideChord

/-!
# A two-query obstruction at the even budgets through sixteen

At these budgets, increasing the number of sites allowed by one
only increases the maximum duration by one. The next two queries
after a maximum-duration interval must therefore use two different
new sites. Overlap gives a two-site jump for the support size of
a shifted window at suitable distances.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Slide
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (trace rangeSize)

variable {m d : Nat} {A : List Point} {s : State}

theorem step_record (hm : m≤16) (he : m%2=0) :
    cap (m+1)=cap m+1 := by
  have ht : ∀ i : Fin 17, i.val%2=0 → cap (i.val+1)=cap i.val+1 := by decide
  exact ht ⟨m,by omega⟩ he

theorem fresh_two (hc : Verified) (hm : m≤16) (he : m%2=0)
    (ha : A.length≤m) (h : Covers s (cap m) A) :
    trace s (cap m)∉A ∧ trace s (cap m+1)∉A ∧ trace s (cap m)≠trace s (cap m+1) := by
  have ht (p : Point) (h₀ : trace s (cap m)∈p::A)
      (h₁ : trace s (cap m+1)∈p::A) : False := by
    have hb : Covers s (cap m+2) (p::A) := by
      intro i hi
      by_cases hu : i<cap m
      · exact List.mem_cons_of_mem _ (h _ hu)
      rcases (show i=cap m ∨ i=cap m+1 by omega) with rfl|rfl
      · exact h₀
      · exact h₁
    have hh := unrestricted hc (by omega : m+1≤18) (by rw [List.length_cons];omega) hb
    rw [step_record hm he] at hh
    omega
  refine ⟨fun h₀ => ht _ (List.mem_cons_of_mem _ h₀) List.mem_cons_self,
    fun h₁ => ht _ List.mem_cons_self (List.mem_cons_of_mem _ h₁),?_⟩
  intro hp
  exact ht _ (List.mem_cons.mpr (Or.inl hp)) List.mem_cons_self

theorem jump_sum (hc : Verified) (hm : m≤16) (he : m%2=0)
    (hl : 2≤d) (hu : cap (m-1)+d<cap m) (s : State) :
    2*(m+1)≤rangeSize s (cap m)+rangeSize (run s d) (cap m) := by
  have hp : 0<m := by
    by_cases ht : m=0
    · subst m
      change cap 0+d<cap 0 at hu
      omega
    · omega
  have hb := step_record hm he
  have h₁ := cost hc (by omega : m+1≤18)
    (by omega : cap (m+1)<cap m+d) s
  have h₂ := cost hc (by omega : m-1≤18)
    (by omega : cap (m-1)<cap m-d) (run s d)
  have hh := equal_span s (by omega : d≤cap m)
  omega

theorem close_step (hm : m≤16) (he : m%2=0) (hp : 4≤m) :
    cap (m-1)+2<cap m := by
  have ht : ∀ i : Fin 17, i.val%2=0 → 4≤i.val →
      cap (i.val-1)+2<cap i.val := by decide
  exact ht ⟨m,by omega⟩ he hp

theorem jump (hc : Verified) (hm : m≤16) (he : m%2=0) (hp : 4≤m)
    (ha : rangeSize s (cap m)≤m) : m+2≤rangeSize (run s 2) (cap m) := by
  have ht := jump_sum hc hm he (Nat.le_refl 2) (close_step hm he hp) s
  omega

theorem four_windows (hc : Verified) (hm : m≤16) (he : m%2=0)
    (hp : 4≤m) (s : State) : 4*(m+1)≤load s (cap m) 4 := by
  have ht (t : State) := jump_sum hc hm he (Nat.le_refl 2) (close_step hm he hp) t
  have h₀ := ht s
  have h₁ := ht (run s 1)
  rw [←run_add,show 1+2=3 by rfl] at h₁
  rw [show 4=(((0+1)+1)+1)+1 by rfl,load_succ,load_succ,load_succ,load_succ,
    load_zero,run_zero]
  simp only [Nat.zero_add] at *
  omega

end LangtonsAnt.RangePower.Root.TraceBook.Slide
