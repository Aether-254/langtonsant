import SignReaderBox

/-!
# Local count and standardness from even parity alone

The reader restarts at a, so it asks no question about an earlier
window. The 104 transfer still needs the separately checked
finite-active-limit bridge.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t A B C D : Nat}
  {u v : Nat → Bool} {f g : Nat → Prop} {p : Point}

def shiftedFilm (F : Film) (a : Nat) : Film := fun i k => F (a+i) k

def localSize (F : Film) (a n : Nat) :=
  build (clip (shiftedFilm F a) (max n (need n)) n) n 0

theorem shifted_points (s : State) (a i n : Nat) :
    points (run s a) i n = points s (a+i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [points,ih,←run_add,←Nat.add_assoc]

theorem shifted_size (s : State) (a i n : Nat) :
    size (run s a) i n=size s (a+i) n := congrArg List.length (shifted_points _ _ _ _)

theorem reel_shift (s : State) (a : Nat) :
    shiftedFilm (reel s) a = reel (run s a) := by
  funext i k
  unfold shiftedFilm reel
  rw [shifted_size]

theorem localSize_eq (s : State) (a n : Nat) : localSize (reel s) a n=size s a n := by
  unfold localSize
  rw [reel_shift,clipped _ (Nat.le_max_right _ _) (Nat.le_refl _) (by omega),
    shifted_size,Nat.add_zero]

def KeepsUp (F : Film) (a : Nat) :=
  ∀ d, 0<d → ∀ B, ∃ n, B≤n ∧
    ∀ T, ∃ b, T≤b ∧ d*localSize F b n ≤ d*localSize F a n+n

theorem keeps_up : KeepsUp (reel s) a ↔ Follows s a := by
  unfold KeepsUp Follows
  simp only [localSize_eq]

theorem standard (hs : Supply s) (hb : Bridge104 s) (a : Nat) :
    EventuallyStandard s ↔ Matches (reel s) 104 ∧ KeepsUp (reel s) a := by
  rw [scan_iff,keeps_up]
  exact standard_follows hs hb a

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader
