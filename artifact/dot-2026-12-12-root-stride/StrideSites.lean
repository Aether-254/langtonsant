import StrideColor
import StridePhase

/-!
# Distinct sites, by parity class and in total

Only queries at times in the half-open window are charged. The
terminal pose is not included in the support.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
open Mouth.Pocket.Ten (rangeSize trace)
open Mouth.Pocket.Ten.Track (seen_mem seen_nodup)
noncomputable section

variable {s : State} {A : List Point} {C : Hue} {m n : Nat}

theorem marked_sites (s : State) (C : Hue) (n : Nat) :
    Marked C (part C (sites s n)) s n := by
  intro i hi he
  exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hi,rfl⟩,decide_eq_true he⟩

theorem Marked.cost (h : Marked C A s n) : (part C (sites s n)).length≤A.length := by
  apply List.Nodup.length_le_of_subset
  · exact (seen_nodup (trace s) n).filter _
  intro p hp
  obtain ⟨he,hm⟩ := List.mem_filter.mp hp
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp he
  exact h i hi (of_decide_eq_true hm)

theorem budget_of (hc : scan 56 [] Profile.white=true) (ht : LateTrial)
    (hm : 0<m) (hu : m≤3) (C : Hue) :
    (∃ s, FiniteSupport s.board ∧ (part C (sites s n)).length≤m) ↔ n<20*m := by
  constructor
  · rintro ⟨s,_,hl⟩
    exact marked_upper hc hm hu hl (marked_sites s C n)
  · intro hn
    obtain ⟨s,A,hf,hl,h⟩ := (marked_of hc ht hm hu C).mpr hn
    exact ⟨s,hf,Nat.le_trans h.cost hl⟩

theorem every_of (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (hn : 20*m≤n) (s : State) (C : Hue) :
    m+1≤(part C (sites s n)).length := by
  apply Nat.lt_of_not_ge
  intro hl
  exact Nat.not_lt_of_ge hn (marked_upper hc hm hu hl (marked_sites s C n))

theorem range_of (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (hn : 20*m≤n) (s : State) :
    4*(m+1)≤rangeSize s n := by
  have h₀ := every_of hc hm hu hn s (false,false)
  have h₁ := every_of hc hm hu hn s (false,true)
  have h₂ := every_of hc hm hu hn s (true,false)
  have h₃ := every_of hc hm hu hn s (true,true)
  change 4*(m+1)≤(sites s n).length
  rw [←part_lengths,total]
  omega

end
end LangtonsAnt.RangePower.Root.Stride
