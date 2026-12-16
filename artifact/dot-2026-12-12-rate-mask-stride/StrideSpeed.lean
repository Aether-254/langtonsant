import MaskPhase

/-!
# Regular eastern posts with exact gain a per 2p ticks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

structure Rail (s : State) (p a : Nat) : Prop where
  posts : ∀ n, Posts s p n
  gain : ∀ i, (run s (tick p (i+1))).pos.1=(run s (tick p i)).pos.1+↑a

variable {s : State} {p a i n : Nat}

theorem Rail.after (h : Rail s p a) (i : Nat) : Rail (run s (tick p i)) p a := by
  refine ⟨posts_tail h.posts i,?_⟩
  intro j
  rw [←run_add,←run_add,←tick_add,←tick_add,←Nat.add_assoc]
  exact h.gain (i+j)

theorem Rail.at_post (h : Rail s p a) (i : Nat) :
    (run s (tick p i)).pos.1=s.pos.1+↑(i*a) := by
  induction i with
  | zero => simp [tick]
  | succ i ih => rw [h.gain,ih,Nat.succ_mul];omega

/-- The ant can retreat by at most the number of backward moves. -/
def retreat (p a : Nat) := (p-a)/2

private theorem vertical_first (u : State) (hx : u.dir.horizontal=true) :
    (step u).pos.1=u.pos.1 := by
  cases hd : u.dir <;> cases hb : u.board u.pos <;>
    simp [step,hd,hb,turn,move,Direction.right,Direction.left,Direction.horizontal] at hx ⊢

theorem Rail.inside (h : Rail s p a) (ha : tick p i≤n) (hb : n<tick p (i+1)) :
    (run s (tick p i)).pos.1-↑(retreat p a)≤(run s n).pos.1 := by
  rw [tick_succ] at hb
  let j := (n-tick p i)/2
  have hj : j<p := by unfold j;omega
  have h₁ := paired_travel s (tick p i) j
  have h₂ := paired_travel s (tick p i+2*j) (p-j)
  dsimp only at h₁ h₂
  have ht : tick p i+2*j+2*(p-j)=tick p (i+1) := by rw [tick_succ];omega
  rw [ht] at h₂
  have hx : (run s n).pos.1=(run s (tick p i+2*j)).pos.1 := by
    by_cases he : n=tick p i+2*j
    · exact congrArg (fun i => (run s i).pos.1) he
    have hv : (run s (tick p i+2*j)).dir.horizontal=true := by
      rw [h₁.1,(h.posts i).face i (Nat.le_refl _)];rfl
    rw [show n=tick p i+2*j+1 by unfold j;omega,run_succ]
    exact vertical_first _ hv
  rw [hx]
  have := h.gain i
  unfold retreat
  omega

theorem Rail.price (h : Rail s p a) : 0<a ∧ a≤p ∧ a%2=p%2 := by
  have he := h.gain 0
  have hh := (h.posts 1).rise 0 (Nat.zero_lt_succ 0)
  have hw := paired_travel s 0 p
  rw [tick_zero,tick_succ,tick_zero] at he
  rw [tick_succ,tick_zero] at hh
  dsimp only at hw
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.after
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.at_post
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.inside
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Rail.price
