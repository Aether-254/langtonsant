import SluiceLexicon

/-!
# Reversing one full cache transition

At t≥W>0 the W+1 queries are t−W,…,t. Reverse from the current
query at t. A black miss in either direction corresponds exactly
to a black eviction in the opposite direction.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open TimeReversal
open Pigment.Ledger (First)

def backwards (s : State) (t : Nat) := reverseC (run s t)

variable {s : State} {W j i t : Nat}

theorem untouched (hn : ∀ k, j<k → k≤j+W → (run s k).pos≠(run s j).pos) :
    (run s (j+W+1)).board (run s j).pos= !(readColor s j) := by
  have ht := board_unchanged_of_avoids (run s (j+1)) (run s j).pos W
    (by intro i hi;rw [←run_add];exact hn _ (by omega) (by omega))
  rw [←run_add,show j+1+W=j+W+1 by omega] at ht
  rw [ht,run_succ]
  exact flip_same _ _

theorem evicted (s : State) (hW : 0<W) (j : Nat) :
    cacheEviction s W (j+W)≠[] ↔ Exposed s j W := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
    have hh := cacheEviction_position s W (j+W) p hp
    rw [Nat.add_sub_cancel] at hh
    subst p
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hp
    have hn : ∀ k, j<k → k≤j+W → (run s k).pos≠(run s j).pos := by
      intro k hk hu he
      exact of_decide_eq_true hb ((mem_recentCells _ _ _ _).mpr ⟨k,by omega,by omega,he⟩)
    have hw := (List.mem_filter.mp ha).2
    rw [untouched hn] at hw
    exact ⟨by simpa using hw,hn⟩
  · exact fun h => List.ne_nil_of_mem (eviction hW h)

theorem missed (s : State) (W j : Nat) :
    cacheMissBit s W (j+W)=true ↔ readColor s (j+W)=true ∧ First (run s j) W := by
  simp only [cacheMissBit,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right (fun _ => ⟨?_,fresh⟩)
  intro hn i hi he
  rw [←run_add,←run_add] at he
  exact hn ((mem_recentCells _ _ _ _).mpr ⟨j+i,by omega,by omega,he⟩)

theorem pose (s : State) (hi : i≤t) :
    (run (backwards s t) i).pos=(run s (t-i)).pos := by
  have ht := run_reverseC_run s (t-i) i
  rw [Nat.sub_add_cancel hi] at ht
  have hp := congrArg State.pos ht
  exact hp

theorem tint (s : State) (hi : i≤t) :
    readColor (backwards s t) i= !(readColor s (t-i)) := by
  have ht := read_reverseC_run s (t-i) i
  rwa [Nat.sub_add_cancel hi] at ht

theorem key (s : State) (ht : W≤t) :
    readSuffix (backwards s t) W W=reverseBits (readSuffix s W (t+1)) := by
  apply List.ext_getElem (by simp [readSuffix,reverseBits])
  intro i hi _
  have hu : i<W := by simp [readSuffix] at hi;omega
  simp only [readSuffix,reverseBits,List.getElem_map,List.getElem_reverse,List.getElem_range,
    List.length_map,List.length_range,Nat.sub_self,Nat.zero_add]
  rw [tint s (by omega : i≤t)]
  congr 2
  omega

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
