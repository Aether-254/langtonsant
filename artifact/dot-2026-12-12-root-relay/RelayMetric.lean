import RelayGain

/-!
# Fast cuts force a network with short edges

Alternation of the moving axes gives a parity correction: at a
displacement with equal checkerboard color, each coordinate can
change by at most half the time budget, rounded down. On opposite
colors the rounding may go up.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

def Near (p q : Point) (d : Nat) : Prop :=
  2*(q.1-p.1) ≤ d+(weight q-weight p)%2 ∧
  2*(p.1-q.1) ≤ d+(weight q-weight p)%2 ∧
  2*(q.2-p.2) ≤ d+(weight q-weight p)%2 ∧
  2*(p.2-q.2) ≤ d+(weight q-weight p)%2

def Network (A : List Point) (d : Nat) : Prop :=
  ∀ P Q, Part A P Q → P.length<A.length → Q.length<A.length →
    ∃ p∈P, ∃ q∈Q, Near p q d

variable {A P Q : List Point} {p q : Point} {s : State} {i j n m a b d K : Nat}

theorem Near.symm (h : Near p q d) : Near q p d := by
  unfold Near at *
  have he : (weight p-weight q)%2=(weight q-weight p)%2 := by omega
  rw [he]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Near.box (h : Near p q d) :
    q.1≤p.1+↑((d+1)/2) ∧ q.2≤p.2+↑((d+1)/2) := by
  unfold Near at h
  omega

private theorem parity (s : State) (n : Nat) :
    (weight (run s n).pos - weight s.pos - n)%2=0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht (p : Point) (d : Direction) :
        (weight (move p d)-weight p-1)%2=0 := by
      cases d <;> simp only [weight,move] <;> omega
    have hu : (weight (run s (n+1)).pos-weight (run s n).pos-1)%2=0 :=
      ht (run s n).pos (step (run s n)).dir
    omega

theorem move_near (s : State) (hi : i≤j) (hd : j≤i+d) :
    Near (run s i).pos (run s j).pos d := by
  let r := (j-i)/2
  have hm := Shift.paired (run s i) r
  unfold Near
  by_cases hj : j=i+2*r
  · rw [hj,run_add]
    omega
  · have ht : j=i+2*r+1 := by unfold r at *;omega
    have hu := Mouth.Pocket.Ten.unit_step (run s i) (2*r)
    unfold Mouth.Pocket.Ten.Track.UnitMove Mouth.Pocket.Ten.trace at hu
    have hp := parity (run s i) (2*r+1)
    have hz : (weight (run (run s i) (2*r+1)).pos-weight (run s i).pos)%2=1 := by omega
    rw [ht,Nat.add_assoc,run_add,hz]
    omega

theorem arrow_near (h : Arrow A P Q s i j ∨ Arrow A Q P s i j)
    (hd : j≤i+d) : ∃ p∈P, ∃ q∈Q, Near p q d := by
  rcases h with h|h
  · exact ⟨_,h.2.1,_,h.2.2.1,move_near _ (Nat.le_of_lt h.1) hd⟩
  · exact ⟨_,h.2.2.1,_,h.2.1,(move_near _ (Nat.le_of_lt h.1) hd).symm⟩

def cutoff (b K : Nat) := (K+b-1)/b

theorem cutoff_le (hb : 0<b) (K : Nat) : K≤b*cutoff b K := by
  have := Nat.div_add_mod (K+b-1) b
  have := Nat.mod_lt (K+b-1) hb
  unfold cutoff
  omega

theorem excess (hv : Valid m a b K) (hb : 0<b) (hl : A.length≤m+1)
    (hn : b*n+K<a*inside A s n) : Network A (cutoff b K) := by
  intro P Q ha hp hq
  have ht := undirected ha (fun t i => hv t P (by omega) i)
    (fun t i => hv t Q (by omega) i) (cutoff_le hb K) s n
  have he : 0<both A P Q (cutoff b K) s n := by
    apply Nat.lt_of_not_ge
    intro hz
    rw [show both A P Q (cutoff b K) s n=0 by omega,Nat.zero_add,Nat.mul_one] at ht
    omega
  unfold both at he
  by_cases hd : 0<freq A P Q (cutoff b K) s n
  · obtain ⟨i,j,_,hi,hw⟩ := freq_pos hd
    exact arrow_near (Or.inl hw) hi
  · obtain ⟨i,j,_,hi,hw⟩ := freq_pos (by omega : 0<freq A Q P (cutoff b K) s n)
    exact arrow_near (Or.inr hw) hi

theorem prominent (hv : Valid m a b K) (hb : 0<b) (hl : A.length≤m+1)
    (hn : b*n ≤ a*inside A s n) (ht : toll m a b K<gain b K*n) :
    Network A (stepSize b K) := by
  intro P Q ha hp hq
  obtain ⟨i,j,_,hi,hw⟩ := cross hv hb ha (by omega) (by omega) hn ht
  exact arrow_near hw hi

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay
