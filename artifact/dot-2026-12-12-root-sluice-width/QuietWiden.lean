import QuietRewind

/-!
# Widening quiet intervals by prepending history

Suppose run s r is a seed covered by its next V reads. At time
r+V the width-(V+r) cache contains all black sites. No query in
the added r-step history can be evicted black in the first r
transitions after that time: its remaining black would contradict
coverage. Later, a wider eviction implies the corresponding
earlier narrow eviction. The all-stored invariant prevents misses.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Width
open Exact (Stored)
open Pigment.Ledger (Covered)
open Lexicon (mark)

variable {s : State} {f : FiniteState} {V r i n : Nat}

theorem stored (he : run s r=f.toState) (hc : Covered f V) :
    Stored s (V+r) (V+r) := by
  intro p hp
  have hh := Exact.stored_of_covered hc
  rw [←he] at hh
  rw [Nat.add_comm V r,run_add] at hp
  obtain ⟨i,hi,_,ht⟩ := (mem_recentCells _ _ _ _).mp (hh p hp)
  rw [←run_add] at ht
  exact (mem_recentCells _ _ _ _).mpr ⟨r+i,by omega,by omega,ht⟩

theorem protected_prefix (he : run s r=f.toState) (hc : Covered f V) (hi : i<r) :
    ¬Exposed s i (V+r) := by
  intro h
  have hs : Exposed s i (r-i-1) := ⟨h.1,fun k hk hu => h.2 k hk (by omega)⟩
  have hb := stays hs
  rw [show i+(r-i-1)+1=r by omega,he] at hb
  obtain ⟨k,hk,ht⟩ := hc _ (of_decide_eq_true hb)
  rw [←he,←run_add] at ht
  exact h.2 (r+k) (by omega) (by omega) ht

theorem later (he : run s r=f.toState) (hi : r≤i)
    (h : Exposed s i (V+r)) : Exposed f.toState (i-r) V := by
  rw [←he]
  constructor
  · rw [Exact.shifted,Nat.add_sub_of_le hi]
    exact h.1
  · intro k hk hu hh
    rw [←run_add,←run_add,Nat.add_sub_of_le hi] at hh
    exact h.2 (r+k) (by omega) (by omega) hh

theorem widen (hV : 0<V) (he : run s r=f.toState) (hc : Covered f V)
    (hz : mark f.toState V V n=0) :
    mark s (V+r) (V+r) (n+r)=0 := by
  have hp : 0<V+r := by omega
  apply (Stored.quiet hp (stored he hc)).mpr
  intro i hi
  apply Classical.byContradiction
  intro hn
  rw [Nat.add_comm (V+r) i] at hn
  have h := (TwoWay.evicted s hp i).mp hn
  by_cases hu : i<r
  · exact protected_prefix he hc hu h
  have ht := later he (by omega) h
  have hh := (TwoWay.evicted f.toState hV (i-r)).mpr ht
  rw [Nat.add_comm (i-r) V] at hh
  exact hh (Lexicon.empty hz (by omega : i-r<n)).2

theorem widen_finite (hV : 0<V) (hc : Covered f V) (hz : mark f.toState V V n=0)
    (r : Nat) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length≤f.black.length+r ∧
      mark g.toState (V+r) (V+r) (n+r)=0 := by
  obtain ⟨g,he,hd,hl⟩ := finite_rewind f r
  exact ⟨g,hd,hl,widen hV he hc hz⟩

end LangtonsAnt.BlackCountBound.Sluice.Width
