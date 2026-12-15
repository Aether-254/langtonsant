import SwellFace

/-!
# Rigid charged profiles on the parallel P = 6W+40

At every pair of complementary odd cut prefixes between the two
end windows, the incoming tickets earn exactly six. No interior
row can spend more on visits than its two separate tickets.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Swell
open OddTransit Wall TwoCellDiagonal Sunset
variable (w : Word)

/-- Ticket on the inward side of the last odd row in a prefix of d cuts. -/
noncomputable def inward (s : Bool) (d : Nat) :=
  Lagoon.ticket w (w.layerAt s (d-1)) (!s)

theorem range (s : Bool) (d : Nat) : 1 ≤ inward w s d ∧ inward w s d ≤ 5 :=
  Lagoon.range _ _ _

theorem seam (s : Bool) {d : Nat} (hd : 1 ≤ d) :
    6 ≤ inward w s d + Lagoon.ticket w (w.layerAt s (d+1)) s := by
  cases s
  · have := Lagoon.seam w (w.layerAt false (d-1))
    rw [show w.layerAt false (d-1)+2=w.layerAt false (d+1) by simp [Word.layerAt];omega] at this
    exact this
  · have := Lagoon.seam w (w.layerAt true (d+1))
    rw [show w.layerAt true (d+1)+2=w.layerAt true (d-1) by simp [Word.layerAt];omega] at this
    rw [Nat.add_comm]
    exact this

theorem step (s : Bool) {d : Nat} (hd : 1 ≤ d) (hn : d+2≤w.span)
    (ho : d%2=1) :
    w.mass s d+6+inward w s (d+2) ≤ w.mass s (d+2)+inward w s d := by
  let t := w.layerAt s (d+1)
  have hs := w.span_cast
  have hm := w.charge_pair s (k:=d+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hm
  have ht := TwoCellDiagonal.topLayer_odd w.ok w.drift
  have hb := TwoCellDiagonal.botLayer_odd w.ok w.drift
  have he := Lagoon.conserved w (t:=t)
    (by cases s <;> simp [t,Word.layerAt] <;> omega)
    (by cases s <;> simp [t,Word.layerAt] <;> omega)
    (by cases s <;> simp [t,Word.layerAt] <;> omega)
  have hh := seam w s hd
  change 6≤inward w s d+Lagoon.ticket w t s at hh
  change w.mass s (d+2)=w.mass s d+visits w.P w.read t at hm
  change w.mass s d+6+Lagoon.ticket w t (!s) ≤ _
  cases s <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem propagate (s : Bool) {d n : Nat} (hl : 1≤d) (hd : d≤n) (hn : n≤w.span)
    (ho : d%2=1) (he : n%2=1) :
    w.mass s d+3*(n-d)+inward w s n ≤ w.mass s n+inward w s d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=d
    · rw [h];omega
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have := ih k (by omega) (by omega) (by omega)
    have := step w s (d:=k) (by omega) hn (by omega)
    omega

theorem meet {d n : Nat} (hd : 1≤d) (hn : 1≤n) (hw : d+n=w.span) :
    6≤inward w false d+inward w true n := by
  have hs := w.span_cast
  have h := seam w false hd
  rw [show w.layerAt false (d+1)=w.layerAt true (n-1) by simp [Word.layerAt];omega] at h
  exact h

def Contact : Prop := 20≤w.span ∧ w.P=6*w.span+40

theorem profile (tab : Sunset.Checked) (hp : Contact w)
    {d n : Nat} (hd : 9≤d) (hn : 11≤n) (he : d+n=w.span) (ho : d%2=1) :
    w.mass false d=3*d+9+inward w false d ∧
    w.mass true n=3*n+5+inward w true n ∧
    inward w false d+inward w true n=6 := by
  obtain ⟨hw,hp⟩ := hp
  have hs := w.span_cast
  have ha := forty_of_check tab.dusk w.ok w.drift (by unfold layerWidth;omega)
  rw [← w.mass_charge] at ha
  have hb := lower_face w ha (by omega)
  have hu := upper w tab.upper hw
  change inward w false 9+36≤w.mass false 9 at hb
  change inward w true 11+38≤w.mass true 11 at hu
  have := w.span_even
  have := propagate w false (by decide) hd (by omega) (by decide) ho
  have := propagate w true (by decide) hn (by omega) (by decide) (by omega)
  have := meet w (by omega) (by omega) he
  have hc := w.split_mass false he
  rw [Bool.not_false] at hc
  omega

end LangtonsAnt.RankPorts.TwinWall.Swell
