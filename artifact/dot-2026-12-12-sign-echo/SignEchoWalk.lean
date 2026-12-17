import SignEchoPulse

/-!
# Propagating known sizes through an omitted critical length

Assume the comparison is known up to length m+1. Equality of the
two Next bits at one offset gives equality there at length m+2.
The next length's parity relates each pair of adjacent offsets, so
the agreement at one offset propagates both ways.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def RowsUp (s z : State) (T U n : Nat) :=
  ∀ a m, m≤n → size s (T+a) m=size z (U+a) m

theorem RowsUp.seed (h : RowsUp s z T U (m+1))
    (he : Jump s T (m+1) a ↔ Jump z U (m+1) a) :
    size s (T+a) (m+2)=size z (U+a) (m+2) := by
  have hs := mixed s (T+a) m
  have hz := mixed z (U+a) m
  have h₁ := h a (m+1) (by omega)
  have h₂ := h (a+1) (m+1) (by omega)
  have h₃ := h (a+1) m (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ h₃
  unfold Jump at he
  rw [propext he] at hs
  omega

theorem RowsUp.walk (h : RowsUp s z T U (m+1)) (hr : (m+2)%4=1)
    (he : size s (T+a) (m+3)%2=size z (U+a) (m+3)%2) :
    size s (T+a) (m+2)=size z (U+a) (m+2) ↔
    size s (T+(a+1)) (m+2)=size z (U+(a+1)) (m+2) := by
  have hs := zero_turn s (T+a) (by omega : (m+1+2)%4≠1)
  have hz := zero_turn z (U+a) (by omega : (m+1+2)%4≠1)
  rw [show m+1+2=m+3 by omega,show m+1+1=m+2 by omega] at hs hz
  have h₂ := h (a+1) (m+1) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ ⊢
  constructor
  · intro hx
    exact recover_last h₂ (by rw [show m+1+1=m+2 by omega];omega)
  intro hx
  exact recover_last (h a (m+1) (by omega)) (by rw [show m+1+1=m+2 by omega];omega)

theorem spread {q : Nat → Prop} (h : ∀ i, q i ↔ q (i+1)) (he : q j) (a : Nat) :
    q a := by
  have eq (i : Nat) : q 0 ↔ q i := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih => exact ih.trans (h i)
  exact (eq a).mp ((eq j).mpr he)

theorem RowsUp.recover (h : RowsUp s z T U (m+1)) (hr : (m+2)%4=1)
    (he : ∀ a, size s (T+a) (m+3)%2=size z (U+a) (m+3)%2) (a : Nat) :
    size s (T+a) (m+2)=size z (U+a) (m+2) := by
  obtain ⟨j,hj⟩ := somewhere s z T U (m+1)
  exact spread (q:=fun i => size s (T+i) (m+2)=size z (U+i) (m+2))
    (fun i => h.walk hr (he i)) (h.seed hj) a

theorem RowsUp.extend (h : RowsUp s z T U (m+1)) (hr : (m+2)%4≠1) (a : Nat) :
    size s (T+a) (m+2)=size z (U+a) (m+2) := by
  have hs := zero_turn s (T+a) hr
  have hz := zero_turn z (U+a) hr
  have h₁ := h a (m+1) (by omega)
  have h₂ := h (a+1) (m+1) (by omega)
  have h₃ := h (a+1) m (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ h₃
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo
