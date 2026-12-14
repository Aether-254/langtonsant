import CloudSamples

/-!
# Recurrent centers and prefix clouds

Unbounded counts on any family imply recurrence in the actual run.
For prefixes the converse holds. In particular there is a universal
rooted order and a common sequence of prefix lengths whenever p recurs.
-/

namespace LangtonsAnt.RangePower.Patch
open DiagonalStrip (visitTimes visitTimes_nodup mem_visitTimes)
noncomputable section

variable {s : State} {p : Point} {F : Nat → Nat → Prop}

theorem Unbounded.recurrent (h : Unbounded F s p) :
    Recurrent (fun n => (run s n).pos) p := by
  intro N
  obtain ⟨T,n,_,hv⟩ := h N
  apply Classical.byContradiction
  intro hn
  have he : visitTimes (run s T) p n ⊆ List.range N := by
    intro i hi
    have hp := (mem_visitTimes.mp hi).2
    rw [←run_add] at hp
    exact List.mem_range.mpr (Nat.lt_of_not_ge fun hu => hn ⟨T+i,by omega,hp⟩)
  have hu := (visitTimes_nodup _ _ _).length_le_of_subset he
  rw [List.length_range] at hu
  exact Nat.not_le.mpr hv hu

theorem prefix_iff :
    Unbounded (fun T _ => T=0) s p ↔ Recurrent (fun n => (run s n).pos) p := by
  refine ⟨Unbounded.recurrent,?_⟩
  intro h M
  suffices ∃ n, M < Mouth.tally (fun q => q=p) s n by
    obtain ⟨n,hn⟩ := this
    exact ⟨0,n,rfl,by rw [run_zero,visits,Mouth.visits_eq];exact hn⟩
  induction M with
  | zero =>
    obtain ⟨t,_,ht⟩ := h 0
    refine ⟨t+1,?_⟩
    rw [Mouth.tally_end,ite_eq_left ht]
    omega
  | succ M ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨t,ht,he⟩ := h n
    have hu := Mouth.tally_progress (fun q => q=p) s ht
    refine ⟨t+1,?_⟩
    rw [Mouth.tally_end,ite_eq_left he]
    omega

theorem recurrent_order (h : Recurrent (fun n => (run s n).pos) p) (B : Nat → Nat) :
    ∃ (q : Nat → Point) (n : Nat → Nat), Rooted p q ∧
      (∀ i, Recurrent (fun t => (run s t).pos) (q i)) ∧
      (∀ k, n k < n (k+1)) ∧
      (∀ k, ∀ i ≤ k, B k < visits s (n k) (q i) ∧
        visits s (n k) p ≤ toll i * visits s (n k) (q i)) ∧
      ∀ k, ∀ i ≤ k+1, (k+3) * n k < visits s (n (k+1)) (q i) := by
  obtain ⟨q,T,n,hs,hb⟩ := (prefix_iff.mpr h).sample_above B
  have hT : ∀ k, T k = 0 := hs.member
  refine ⟨q,n,hs.rooted,fun i => (hs.unbounded i).recurrent,hs.longer,?_,?_⟩
  · intro k i hi
    simpa only [hT,run_zero] using And.intro (hb k i hi) (hs.compare k i hi)
  · intro k i hi
    simpa only [hT,run_zero] using hs.growth k i hi

end
end LangtonsAnt.RangePower.Patch
