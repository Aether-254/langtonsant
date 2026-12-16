import BeamGuide

/-!
# A one-axis retreat bound between equally spaced fresh samples
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

def tick (q i : Nat) := (2*q)*i

def depth (q : Nat) := (q-1)/2

/-- State times, not departure times. Additional records may occur
anywhere between these samples. There is no condition on y. -/
structure Posts (s : State) (q N : Nat) : Prop where
  face : ∀ i≤N, (run s (tick q i)).dir=.east
  fresh : ∀ i≤N, ∀ p : Point, (run s (tick q i)).pos.1≤p.1 →
    (run s (tick q i)).board p=false
  rise : ∀ i<N, (run s (tick q i)).pos.1<(run s (tick q (i+1))).pos.1

variable {q N i j n : Nat} {s : State}

theorem tick_add (q i j : Nat) : tick q (i+j)=tick q i+tick q j := Nat.mul_add ..
theorem tick_succ (q i : Nat) : tick q (i+1)=tick q i+2*q := Nat.mul_succ ..
theorem tick_zero (q : Nat) : tick q 0=0 := rfl

theorem Posts.advance (h : Posts s q N) (hij : i≤j) (hj : j≤N) :
    (run s (tick q i)).pos.1+↑j-↑i≤(run s (tick q j)).pos.1 := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];omega
    have := ih (by omega) (by omega)
    have := h.rise j (by omega)
    omega

private theorem same_x (u : State) (hx : u.dir.horizontal=true) :
    (step u).pos.1=u.pos.1 := by
  cases hd : u.dir <;> cases hb : u.board u.pos <;>
    simp [step,hd,hb,turn,move,Direction.right,Direction.left,Direction.horizontal] at hx ⊢

theorem Posts.retreat (h : Posts s q N) (hi : i<N)
    (ha : tick q i≤n) (hb : n<tick q (i+1)) :
    (run s (tick q i)).pos.1-↑(depth q)≤(run s n).pos.1 := by
  rw [tick_succ] at hb
  let j := (n-tick q i)/2
  have hj : j<q := by unfold j;omega
  have h₁ := paired_travel s (tick q i) j
  have h₂ := paired_travel s (tick q i+2*j) (q-j)
  dsimp only at h₁ h₂
  have ht : tick q i+2*j+2*(q-j)=tick q (i+1) := by rw [tick_succ];omega
  rw [ht] at h₂
  have hx : (run s n).pos.1=(run s (tick q i+2*j)).pos.1 := by
    by_cases he : n=tick q i+2*j
    · rw [he]
    have hv : (run s (tick q i+2*j)).dir.horizontal=true := by
      rw [h₁.1,h.face i (by omega)];rfl
    rw [show n=tick q i+2*j+1 by unfold j;omega,run_succ]
    exact same_x _ hv
  rw [hx]
  have := h.rise i hi
  unfold depth
  omega

theorem Posts.guard (h : Posts s q N) (hq : 0<q)
    (ha : tick q (i+depth q)≤n) (hb : n<tick q N) :
    (run s (tick q i)).pos.1≤(run s n).pos.1 := by
  have hp : 0<2*q := by omega
  let j := n/(2*q)
  have he : i+depth q≤j := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];exact ha)
  have hf : j<N := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm];exact hb)
  have h₁ := h.advance (show i≤j by omega) (by omega)
  have h₂ := h.retreat hf (Nat.mul_div_le n (2*q)) (Nat.lt_mul_div_succ n hp)
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.retreat
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.guard
