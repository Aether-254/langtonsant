import SuffixLexicon
import DuoHue

/-!
# Rounding cache widths down to a multiple of four

The recent list is tested before the current transition. Returning
to a site takes a multiple of four transitions, so the black miss
stream does not change when a width gains up to three steps above
a multiple of four. Positions with old timestamps can have changed
in the list, but none of those can match the current query.
-/

namespace LangtonsAnt.BlackCountBound.Lag
open RangePower.Root.Phase (hue)
open RangePower.Root.Duo.HueClock (congruent)

def round (W : Nat) := W-W%4

variable {s : State} {i j r V W a n : Nat}

theorem clip (W : Nat) : round W%4=0 ∧ round W+W%4=W := by
  unfold round
  omega

theorem multiples (h : (run s i).pos=(run s j).pos) (hij : i≤j) : (j-i)%4=0 := by
  apply congruent (s:=run s i)
  rw [←run_add,Nat.add_sub_of_le hij,h]

theorem aligned (hv : V%4=0) (hr : r<4) (s : State) (n : Nat) :
    (run s n).pos∈recentCells s (V+r) n ↔ (run s n).pos∈recentCells s V n := by
  rw [mem_recentCells,mem_recentCells]
  constructor
  · rintro ⟨i,hi,ht,he⟩
    have := multiples he (Nat.le_of_lt hi)
    exact ⟨i,hi,by omega,he⟩
  · rintro ⟨i,hi,ht,he⟩
    exact ⟨i,hi,by omega,he⟩

theorem query (s : State) (W n : Nat) :
    (run s n).pos∈recentCells s W n ↔ (run s n).pos∈recentCells s (round W) n := by
  have ht := aligned (clip W).1 (Nat.mod_lt W (by decide : 0<4)) s n
  rwa [(clip W).2] at ht

theorem bit (hv : V%4=0) (hr : r<4) (s : State) (n : Nat) :
    cacheMissBit s (V+r) n=cacheMissBit s V n := by
  simp only [cacheMissBit,decide_not,aligned hv hr]

theorem rounded (s : State) (W n : Nat) :
    cacheMissBit s W n=cacheMissBit s (round W) n := by
  have ht := bit (clip W).1 (Nat.mod_lt W (by decide : 0<4)) s n
  rwa [(clip W).2] at ht

theorem misses (hv : V%4=0) (hr : r<4) (s : State) (a n : Nat) :
    missCount s (V+r) a n=missCount s V a n := by
  unfold missCount
  simp only [bit hv hr]

theorem round_misses (s : State) (W a n : Nat) :
    missCount s W a n=missCount s (round W) a n := by
  have ht := misses (clip W).1 (Nat.mod_lt W (by decide : 0<4)) s a n
  rwa [(clip W).2] at ht

end LangtonsAnt.BlackCountBound.Lag
