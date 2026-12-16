import BeamRetreat

/-!
# A finite read fingerprint at two fresh posts determines a genuine future
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

def memory (q : Nat) := tick q (depth q)

def vector (s : State) (t P : Nat) : Point :=
  subPoint (run s (t+P)).pos (run s t).pos

def Same (s : State) (q i j : Nat) :=
  ∀ r<memory q, readColor s (tick q i+r)=readColor s (tick q j+r)

variable {s : State} {q N i j : Nat}

theorem pair_tick (q : Nat) (h : i≤j) :
    tick q i+tick q (j-i)=tick q j := by rw [←tick_add,Nat.add_sub_of_le h]

theorem Posts.pair (h : Posts s q N) (hi : i<j) (hj : j≤N) :
    let t := tick q i
    let P := tick q (j-i)
    let w := vector s t P
    ↑(j-i)≤w.1 ∧ Guide (run s t).pos.1 w (run s t) (run (run s t) P) := by
  have he := pair_tick q (Nat.le_of_lt hi)
  have hv := h.advance (Nat.le_of_lt hi) hj
  dsimp only [vector,subPoint]
  rw [←run_add,he]
  refine ⟨by omega,?_,?_,?_⟩
  · apply Prod.ext <;> simp only [translate,addPoint] <;> omega
  · exact (h.face i (by omega)).trans (h.face j hj).symm
  intro p hp
  simp only [translate,subPoint] at hp ⊢
  rw [h.fresh i (by omega) _ (by dsimp only;omega),h.fresh j hj _ (by omega)]

theorem Posts.lock (h : Posts s q N) (hq : 0<q) (hi : i<j) (hj : j+depth q≤N)
    (hs : Same s q i j) :
    let t := tick q i
    let P := tick q (j-i)
    let w := vector s t P
    ↑(j-i)≤w.1 ∧ HighwayFrom s t P w ∧
      ∀ r, readColor s (t+r)=readColor s (t+r+P) := by
  let t := tick q i
  let P := tick q (j-i)
  have hp : 0<P := Nat.mul_pos (by omega) (by omega)
  have he : t+P=tick q j := pair_tick q (Nat.le_of_lt hi)
  obtain ⟨hv,hg⟩ := h.pair hi (by omega)
  have hc (r : Nat) (hr : r<memory q) :
      readColor (run s t) r=readColor (run s t) (r+P) := by
    have := hs r hr
    unfold readColor at this ⊢
    rw [←run_add,←run_add,show t+(r+P)=tick q j+r by omega]
    exact this
  have hb (r : Nat) (ha : memory q≤r) (hr : r<memory q+P) :
      (run s t).pos.1≤(run (run s t) r).pos.1 := by
    rw [←run_add]
    apply h.guard hq
    · rw [tick_add]
      exact Nat.add_le_add_left ha _
    have hl : tick q j+memory q≤tick q N := by
      rw [memory,←tick_add]
      exact Nat.mul_le_mul_left _ hj
    omega
  obtain ⟨hh,hr⟩ := hg.pump hp (by omega) hc hb
  refine ⟨hv,highwayFrom_run hh,?_⟩
  intro r
  have := hr r
  unfold readColor at this ⊢
  rw [←run_add,←run_add,←Nat.add_assoc] at this
  exact this

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.pair_tick
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.pair
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.lock
