import MouthOccupation

/-!
# Consequences for repeated entrances

A finite pocket need not constrain any part of the trajectory below
its opening. Visits to the upper side cannot keep accumulating while
the number of misses stays bounded.
-/

namespace LangtonsAnt.Mouth
noncomputable section
open scoped Classical

theorem tally_end (f : Point → Prop) (s : State) (n : Nat) :
    tally f s (n+1) = tally f s n + if f (run s n).pos then 1 else 0 := by
  by_cases h : f (run s n).pos <;> simp [tally,times,List.range_succ,h]

theorem tally_progress (f : Point → Prop) (s : State) {m n : Nat} (hm : m≤n) :
    tally f s m ≤ tally f s n := by
  induction n with
  | zero => rw [show m=0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases h : m=n+1
    · rw [h]; exact Nat.le_refl _
    have := ih (by omega)
    rw [tally_end]
    omega

theorem unbounded (f : Point → Prop) (s : State) :
    (∀ T : Nat, ∃ i≥T, f (run s i).pos) ↔
      ∀ K : Nat, ∃ n : Nat, K ≤ tally f s n := by
  constructor
  · intro h K
    induction K with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨i,hi,hf⟩ := h n
      have := tally_progress f s hi
      refine ⟨i+1,?_⟩
      rw [tally_end,ite_eq_left hf]
      omega
  · intro h T
    obtain ⟨n,hn⟩ := h (T+1)
    apply Classical.byContradiction
    intro ha
    have hs : times f s n ⊆ List.range T := by
      intro i hi
      obtain ⟨_,he⟩ := List.mem_filter.mp hi
      apply List.mem_range.mpr
      exact Nat.lt_of_not_ge (fun h => ha ⟨i,h,of_decide_eq_true he⟩)
    have hd : (times f s n).Nodup := List.nodup_range.sublist List.filter_sublist
    have hle := hd.length_le_of_subset hs
    rw [List.length_range] at hle
    unfold tally at hn
    omega

theorem late_miss {s : State} {Y : Int}
    (h : ∀ T : Nat, ∃ i≥T, Y≤(run s i).pos.2) (X : Int) (W H : Nat) :
    ∀ T : Nat, ∃ i≥T, miss X Y W H (run s i).pos := by
  apply (unbounded _ _).mpr
  intro K
  obtain ⟨n,hn⟩ := (unbounded (fun p => Y≤p.2) s).mp h
    ((11*K+24)*(4*H+1)^(degree W+1)+1)
  have hK := forced_spill (W:=W) (H:=H) (K:=K) (Y:=Y) (s:=s) (n:=n) hn X
  exact ⟨n,Nat.le_of_lt hK⟩

theorem half_strip {s : State} {X Y : Int} {W : Nat}
    (h : ∀ T : Nat, ∃ i≥T, Y≤(run s i).pos.2)
    (hb : ∀ i, Y≤(run s i).pos.2 → X≤(run s i).pos.1 ∧ (run s i).pos.1<X+W)
    (H T : Nat) : ∃ i≥T, Y+H≤(run s i).pos.2 := by
  obtain ⟨i,hi,hm⟩ := late_miss h X W H T
  have := hb i hm.1
  unfold miss at hm
  exact ⟨i,hi,by omega⟩

end
end LangtonsAnt.Mouth
