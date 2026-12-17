import SignRunwayWord

/-!
# The local reconstruction step for even-length parity

To infer length m+2 at offset a, we need shorter lengths at a and
a+1. In the critical case a nearby matching event supplies the seed;
the walk reads at most one more query than the length being inferred.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Even (s z : State) (T U L n : Nat) :=
  ∀ a k, 0<k → 4*k+1≤n → a+(4*k+2)≤L → reel s (T+a) k=reel z (U+a) k

theorem Even.trim (h : Even s z T U L n) (hb : B≤L) (hm : m≤n) :
    Even s z T U B m := fun i k hk hn hl => h i k hk (by omega) (by omega)

theorem seed (h : Rows s z T U L (m+1)) (hl : a+(m+2)≤L)
    (he : Jump s T (m+1) a ↔ Jump z U (m+1) a) :
    size s (T+a) (m+2)=size z (U+a) (m+2) := by
  have hs := mixed s (T+a) m
  have hz := mixed z (U+a) m
  have h₁ := h a (m+1) (by omega) (by omega)
  have h₂ := h (a+1) (m+1) (by omega) (by omega)
  have h₃ := h (a+1) m (by omega) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ h₃
  unfold Jump at he
  rw [propext he] at hs
  omega

theorem plain (h : Rows s z T U L (m+1)) (hl : a+(m+2)≤L)
    (hr : (m+2)%4≠1) :
    size s (T+a) (m+2)=size z (U+a) (m+2) :=
  seed h hl (iff_of_false (fun he => by
    have := Wall.clock (Next.same he);omega) (fun he => by
    have := Wall.clock (Next.same he);omega))

theorem relay (h : Rows s z T U L (m+1)) (hl : a+(m+3)≤L)
    (hr : (m+2)%4=1) (hb : Even s z T U L (m+2))
    : size s (T+a) (m+2)=size z (U+a) (m+2) ↔
      size s (T+(a+1)) (m+2)=size z (U+(a+1)) (m+2) := by
  have ht := odd_iff.mp (hb a ((m+2)/4) (by omega) (by omega) (by omega))
  rw [show 4*((m+2)/4)+2=m+3 by omega] at ht
  have hs := zero_turn s (T+a) (by omega : (m+1+2)%4≠1)
  have hz := zero_turn z (U+a) (by omega : (m+1+2)%4≠1)
  rw [show m+1+2=m+3 by omega,show m+1+1=m+2 by omega] at hs hz
  have h₂ := h (a+1) (m+1) (by omega) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc] at h₂ ⊢
  constructor
  · intro he
    exact recover_last h₂ (by rw [show m+1+1=m+2 by omega];omega)
  intro he
  exact recover_last (h a (m+1) (by omega) (by omega))
    (by rw [show m+1+1=m+2 by omega];omega)

theorem critical (h : Rows s z T U L (m+1))
    (hl : a+(m+2)≤L) (hs : m+2+look (m+1)≤L)
    (hr : (m+2)%4=1) (hb : Even s z T U L (m+2)) :
    size s (T+a) (m+2)=size z (U+a) (m+2) := by
  obtain ⟨k,hk,he⟩ := nearby s z T U (m+1)
  let q := fun i => size s (T+i) (m+2)=size z (U+i) (m+2)
  have eq (i : Nat) (hi : i+(m+2)≤L) : q 0 ↔ q i := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      exact (ih (by omega)).trans (relay (a:=i) h (by omega) hr hb)
  have hx : q k := seed h (by omega) he
  exact (eq a hl).mp ((eq k (by omega)).mpr hx)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
