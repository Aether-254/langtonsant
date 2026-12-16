import QuietRank

/-!
# Recovering the exact mod-four location of a guaranteed rank interval

A rank of height h is active for 4h consecutive snapshots.
Its start can be recovered from n and the query phase alone.
The left endpoint is a snapshot, one after the relevant slot.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue hue)
open RangePower.Root.Duo.HueClock (cycle)
open HueArea (Plateau)

def phase (s : State) (C : Hue) : Nat :=
  if hue s.pos=C then 0
  else if hue (run s 1).pos=C then 1
  else if hue (run s 2).pos=C then 2
  else 3

def lag (n φ h : Nat) := (n+5+2*h-φ)%4

def left (n φ h : Nat) := n+2-(2*h+lag n φ h)

def right (n φ h : Nat) := left n φ h+4*h

structure Mark (f : Nat → Nat) (n φ h j t : Nat) : Prop where
  positive : 0<h
  low : n≤t+2*h+2
  high : t+2*h≤n+1
  slot : t%4=φ
  level : Plateau f t (4*h) j

variable {s : State} {C : Hue} {i n φ h j t : Nat} {f : Nat → Nat}

theorem clock (s : State) (i : Nat) :
    hue (run s i).pos=hue (run s (i%4)).pos := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hh : 4≤i
    · have he := ih (i-4) (by omega)
      rw [show (i-4)%4=i%4 by omega] at he
      rw [←he,←cycle (run s (i-4)),←run_add,show i-4+4=i by omega]
    rw [Nat.mod_eq_of_lt (by omega : i<4)]

theorem query (h : hue (run s i).pos=C) : i%4=phase s C := by
  unfold phase
  split
  · rename_i he
    exact HueArea.phase (s:=s) (i:=i) (j:=0) (h.trans he.symm)
  split
  · rename_i he
    exact HueArea.phase (s:=s) (i:=i) (j:=1) (h.trans he.symm)
  split
  · rename_i he
    exact HueArea.phase (s:=s) (i:=i) (j:=2) (h.trans he.symm)
  rename_i h₀ h₁ h₂
  rw [clock] at h
  rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with he|he|he|he
  · rw [he] at h;exact (h₀ h).elim
  · rw [he] at h;exact (h₁ h).elim
  · rw [he] at h;exact (h₂ h).elim
  exact he

theorem alignment (hh : Mark f n φ h j t) :
    t+2*h+lag n φ h=n+1 ∧ left n φ h=t+1 ∧ right n φ h=t+4*h+1 := by
  have := hh.slot
  have := hh.high
  have := hh.low
  unfold right left lag
  omega

theorem endpoints (hh : Mark f n φ h j t) :
    0<left n φ h ∧ left n φ h≤n ∧ n<right n φ h ∧ right n φ h≤2*n+3 := by
  obtain ⟨_,ha,hz⟩ := alignment hh
  have := hh.high
  have := hh.low
  have := hh.positive
  omega

theorem active (hh : Mark f n φ h j t) (ha : left n φ h≤i) (hz : i<right n φ h) :
    j≤f i := by
  obtain ⟨_,hu,hv⟩ := alignment hh
  exact hh.level i (by omega) (by omega)

end LangtonsAnt.BlackCountBound.Sluice.RankClip
