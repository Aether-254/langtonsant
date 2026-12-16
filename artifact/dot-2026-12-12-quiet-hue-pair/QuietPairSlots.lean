import QuietPairParity

/-!
# Every even-visit site uses at least two slots

The number of odd-visit sites in a local replay equals its
distance from its own initial coloring. Comparing one-step
changes at new and old sites bounds discoveries accordingly.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open Pigment
open Pigment.Chronicle (sites total)
open Pigment.Prism (span tree)
open HueMarks (Word replay cost mark)
open XorArea (support support_mem)

variable {s : State} {n : Nat} {w : Word} {p : Point}

theorem queried (hp : p∈support s n) : p∈sites s n := by
  obtain ⟨i,_,hi,he⟩ := HueArea.contact (Nat.zero_le n) (support_mem.mp hp)
  exact Chronicle.mem_sites.mpr ⟨i,hi,he⟩

theorem odd_count (s : State) (n : Nat) :
    (oddSites s n).count true=cost s n := by
  rw [oddSites,List.count_eq_length_filter,List.filter_map,List.length_map,cost]
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset ((Chronicle.distinct_sites _ _).filter _)
    intro p hp
    simpa [mark] using (List.mem_filter.mp hp).2
  apply (XorArea.nodup _ _).length_le_of_subset
  intro p hp
  exact List.mem_filter.mpr ⟨queried hp,by simp [mark,hp]⟩

theorem account (s : State) (n : Nat) : 2*total s n≤n+cost s n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hd := HueMarks.step_total s n
    rw [Chronicle.advance]
    split
    · rename_i hn
      have hr : (run s n).pos∉support s n := by
        intro hx
        obtain ⟨j,hj,he⟩ := Chronicle.mem_sites.mp (queried hx)
        exact (Chronicle.fresh_iff.mp hn) j hj he
      simp only [HueDecode.hit,hr,decide_false,Bool.false_eq_true,ite_false] at hd
      omega
    split at hd <;> omega

theorem parts (v : Word) : v.count true+v.count false=v.length := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b <;> simp only [List.count_cons,List.length_cons] <;> simp <;> omega

theorem width (w : Word) : (parity w).length=span w := by
  rw [parity,oddSites,List.length_map]
  rfl

theorem used (h : w∈tree n) :
    (parity w).count true+2*(parity w).count false≤n := by
  have ha := account (replay w) w.length
  have hp := parts (parity w)
  rw [width] at hp
  have ho : (parity w).count true=cost (replay w) w.length := odd_count _ _
  change 2*span w≤w.length+_ at ha
  have hw := Prism.width h
  omega

end LangtonsAnt.BlackCountBound.Sluice.HuePair
