import SignRunwayLine

/-!
# A finite bound on aligned repeats

A Double at k is a pair of equal-lag Next bits at adjacent starts.
Such pairs at spacing four cannot persist from index i all the way
to i+d when d>4. For d=4 a third pair is already impossible.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def blocks (d : Nat) := max 2 (d/4)
def Pad (s : State) (i d : Nat) := ∀ k, k≤blocks d → Double s (i+4*k) d

theorem line (hd : 4<d) (h : ∀ k, k≤m → Double s (i+4*k) d) :
    (val s i<val s (i+1) →
      val s i+2*(m:Int)≤val s (i+4*m) ∧ val s (i+4*m)<val s (i+4*m+1)) ∧
    (val s (i+1)<val s i →
      val s (i+4*m)+2*(m:Int)≤val s i ∧ val s (i+4*m+1)<val s (i+4*m)) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    omega
  | succ m ih =>
    have hx := ih (fun k hk => h k (by omega))
    have hb := h (m+1) (Nat.le_refl _)
    rw [Nat.mul_succ,←Nat.add_assoc] at hb
    have ⟨hu,hv⟩ := advance hd (h m (by omega)) hb
    rw [Nat.mul_succ,←Nat.add_assoc,show i+4*m+4+1=i+4*m+5 by omega]
    omega

theorem impossible (h : Pad s i d) : False := by
  have h₀ := h 0 (Nat.zero_le _)
  simp only [Nat.mul_zero,Nat.add_zero] at h₀
  have hd := h₀.1.order
  have hm := Wall.clock h₀.1.same
  by_cases he : d=4
  · subst d
    exact four h₀ (h 1 (by unfold blocks;omega)) (h 2 (by unfold blocks;omega))
  have hv := line (by omega : 4<d)
    (fun k hk => h k (Nat.le_trans hk (Nat.le_max_right 2 (d/4))))
  rw [show 4*(d/4)=d by omega] at hv
  have hs : val s (i+d)=val s i := congrArg weight h₀.1.same.symm
  have hx : val s i≠val s (i+1) := (unit s i).changes
  omega

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
