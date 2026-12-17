import SignSliceCell

/-!
# One parity bit per window of length 5, 9, 13, ...

The finite observation box consists of L queries. A tested window
of length m at relative offset a has a+m≤L and m≤n. The singleton
case is constant and omitted.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Rows (s z : State) (T U L n : Nat) :=
  ∀ a m, a+m≤L → m≤n → size s (T+a) m = size z (U+a) m

def Bits (s z : State) (T U L n : Nat) :=
  ∀ a k, 0<k → a+(4*k+1)≤L → 4*k+1≤n →
    size s (T+a) (4*k+1)%2 = size z (U+a) (4*k+1)%2

theorem Rows.bits (h : Rows s z T U L n) : Bits s z T U L n :=
  fun a k _ hl hn => congrArg (·%2) (h a (4*k+1) hl hn)

theorem recover_last (he : size s a m=size z b m)
    (hh : size s a (m+1)%2=size z b (m+1)%2) :
    size s a (m+1)=size z b (m+1) := by
  have := step_options s a m
  have := step_options z b m
  omega

theorem Bits.rows (h : Bits s z T U L n) : Rows s z T U L n := by
  intro a m hl hn
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 => rw [singleton,singleton]
    | d+2 =>
      have h₁ := ih (d+1) (by omega) a (by omega) (by omega)
      by_cases hr : (d+2)%4=1
      · have hm : d+2=4*((d+2)/4)+1 := by omega
        have hh := h a ((d+2)/4) (by omega) (by omega) (by omega)
        rw [←hm] at hh
        exact recover_last h₁ hh
      have h₂ := ih (d+1) (by omega) (a+1) (by omega) (by omega)
      have h₃ := ih d (by omega) (a+1) (by omega) (by omega)
      rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ h₃
      have := zero_turn s (T+a) hr
      have := zero_turn z (U+a) hr
      omega

theorem parity : Rows s z T U L n ↔ Bits s z T U L n :=
  ⟨Rows.bits,Bits.rows⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
