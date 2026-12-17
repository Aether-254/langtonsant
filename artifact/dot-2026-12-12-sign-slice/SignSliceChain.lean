import SignSliceParity

/-!
# Recovering every equal-site pair, not just neighboring visits

The right endpoint at relative index a+d is included precisely when
a+d<L. Bridge visits split a long coincidence into two shorter ones
whose endpoints still belong to the same observation box.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice

open Bilateral Bilateral.Active Profiles

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Turns (s z : State) (T U L n : Nat) :=
  ∀ a d, a+d<L → d<n → (Next s (T+a) (T+a+d) ↔ Next z (U+a) (U+a+d))

def Pairs (s z : State) (T U L n : Nat) :=
  ∀ a d, a+d<L → d<n → (Hit s (T+a) d ↔ Hit z (U+a) d)

theorem tick_eq {q q' : Prop} (h : tick q=tick q') : q ↔ q' := by
  by_cases hq : q <;> by_cases hr : q'
  · exact iff_of_true hq hr
  · rw [tick_on hq,tick_off hr] at h
    omega
  · rw [tick_off hq,tick_on hr] at h
    omega
  exact iff_of_false hq hr

theorem Rows.turns (h : Rows s z T U L n) : Turns s z T U L n := by
  intro a d hl hn
  cases d with
  | zero =>
    exact iff_of_false (fun he => Nat.lt_irrefl _ he.order) (fun he => Nat.lt_irrefl _ he.order)
  | succ d =>
    have hx := mixed s (T+a) d
    have hy := mixed z (U+a) d
    have h₁ := h a (d+1) (by omega) (by omega)
    have h₂ := h a (d+2) (by omega) (by omega)
    have h₃ := h (a+1) (d+1) (by omega) (by omega)
    have h₄ := h (a+1) d (by omega) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc] at h₃ h₄
    apply tick_eq
    omega

theorem cut (h : Hit s a d) (hd : 0<d) :
    Next s a (a+d) ∨
    ∃ k, 0<k ∧ k<d ∧ Hit s a k ∧ Hit s (a+k) (d-k) := by
  by_cases he : ∃ j, a<j ∧ j<a+d ∧ (run s j).pos=(run s a).pos
  · obtain ⟨j,hj,hl,hq⟩ := he
    refine .inr ⟨j-a,by omega,by omega,?_,?_⟩
    · rw [Hit,Delta.Same,show a+(j-a)=j by omega]
      exact hq
    rw [Hit,Delta.Same,show a+(j-a)+(d-(j-a))=a+d by omega,show a+(j-a)=j by omega]
    exact (Eq.trans h hq.symm)
  exact .inl ⟨by omega,Eq.symm h,fun j hj hl hx => he ⟨j,hj,hl,hx⟩⟩

theorem Turns.carry (h : Turns s z T U L n) (hl : a+d<L) (hn : d<n)
    (he : Hit s (T+a) d) : Hit z (U+a) d := by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    by_cases hd : 0<d
    · rcases cut he hd with hq|⟨k,hk,hh,h₁,h₂⟩
      · exact ((h _ _ hl hn).mp hq).same.symm
      have hu := ih k hh (a:=a) (by omega) (by omega) h₁
      rw [Nat.add_assoc T a k] at h₂
      have hv := ih (d-k) (by omega) (a:=a+k) (by omega) (by omega) h₂
      rw [Hit,Delta.Same,←Nat.add_assoc U a k,
        show U+a+k+(d-k)=U+a+d by omega] at hv
      exact hv.trans hu
    rw [show d=0 by omega]
    rfl

theorem Turns.pairs (h : Turns s z T U L n) : Pairs s z T U L n := by
  have hh : Turns z s U T L n := fun a d hl hn => (h a d hl hn).symm
  exact fun _ _ hl hn => ⟨h.carry hl hn,hh.carry hl hn⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice
