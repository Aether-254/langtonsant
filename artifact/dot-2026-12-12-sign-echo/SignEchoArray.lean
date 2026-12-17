import SignEchoWalk

/-!
# One bit at lengths 6, 10, 14, ... recovers the moving strip

All offsets on the suffix are available, not just a finite box.
The exact cap j≤n on reset horizons requires the parity sample of
length 4k+2 whenever 4k+1≤n. That last sample may use n+1 queries.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def ArrayBits (s z : State) (T U n : Nat) :=
  ∀ a k, 0<k → 4*k+1≤n →
    size s (T+a) (4*k+2)%2=size z (U+a) (4*k+2)%2

theorem ArrayBits.up (h : ArrayBits s z T U n) : RowsUp s z T U n := by
  intro a m hm
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 => rw [singleton,singleton]
    | d+2 =>
      have hb : RowsUp s z T U (d+1) :=
        fun x j hj => ih j (by omega) x (by omega)
      by_cases hr : (d+2)%4=1
      · apply hb.recover hr
        intro b
        have hu := h b ((d+2)/4) (by omega) (by omega)
        rwa [show 4*((d+2)/4)+2=d+3 by omega] at hu
      exact hb.extend hr a

theorem RowsUp.array (h : RowsUp s z T U n) : ArrayBits s z T U n := by
  intro a k _ hn
  have ht : RowsUp s z T U (4*k+1) := fun i j hj => h i j (by omega)
  exact congrArg (·%2) (ht.extend (by omega) a)

theorem up_iff : Strip s z T U n ↔ RowsUp s z T U n := by
  constructor
  · intro h a m hm
    have hu : Pairs s z T U (a+m) n := fun i d _ hd => window.mp h i d hd
    exact hu.rows a m (Nat.le_refl _) hm
  intro h
  exact band.mpr (fun a k _ hk => congrArg (·%2) (h a (4*k+1) hk))

theorem array : Strip s z T U n ↔ ArrayBits s z T U n :=
  up_iff.trans ⟨RowsUp.array,ArrayBits.up⟩

def reel (s : State) : Film := fun a k => odd (size s a (4*k+2))

theorem reel_iff : Equal s z T U ↔
    ∀ a k, 0<k → reel s (T+a) k=reel z (U+a) k := by
  rw [strips]
  constructor
  · intro h a k hk
    exact odd_iff.mpr (array.mp (h (4*k+1)) a k hk (Nat.le_refl _))
  intro h n
  exact array.mpr (fun a k hk _ => odd_iff.mp (h a k hk))

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo
