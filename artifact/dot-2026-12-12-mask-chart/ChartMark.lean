import ChartRank

/-!
# A chart selects exactly one vertex on every cycle; the return length is exact
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

variable {f : Nat → Option Nat} {r b : Nat → Nat} {z y i j k : Nat}

theorem move (hl : walk f z k=some z) (hw : walk f z i=some y) :
    walk f y k=some y := by
  have hh := split_walk f z i k
  rw [hw,Option.bind_some,Nat.add_comm,split_walk,hl,Option.bind_some,hw] at hh
  exact hh.symm

theorem back (hl : walk f z k=some z) (hi : i≤k) (hw : walk f z i=some y) :
    walk f y (k-i)=some z := by
  have hh := split_walk f z i (k-i)
  rw [Nat.add_sub_of_le hi,hl,hw,Option.bind_some] at hh
  exact hh.symm

theorem rotate (hc : Circuit f z k) (hw : walk f z i=some y) :
    Circuit f y k := by
  refine ⟨hc.1,move hc.2.1 hw,fun j hj he => ?_⟩
  rw [Turns.loop_mod hc.2.1 i] at hw
  exact hc.2.2 j hj (move he (back hc.2.1 (Nat.le_of_lt (Nat.mod_lt i hc.1)) hw))

theorem length_unique (h : Circuit f z j) (h' : Circuit f z k) : j=k :=
  Nat.le_antisymm (h.2.2 k h'.1 h'.2.1) (h'.2.2 j h.1 h.2.1)

theorem home (h : Guide f r b) (hc : Claim f r z k) (hw : walk f z i=some y) :
    b y=z := by
  have hl := circuit h hc
  rw [Turns.loop_mod hl.2.1 i] at hw
  have hi := Nat.mod_lt i hl.1
  obtain ⟨hr,w,he,rfl⟩ := hc
  have hh := h z
  simp [Local,he,hr] at hh
  cases hi' : i%(r w+1) with
  | zero =>
    rw [hi',walk] at hw
    obtain rfl := Option.some.inj hw
    exact hh.1
  | succ t =>
    rw [hi',walk_next,he,Option.bind_some] at hw
    exact (descend h (by omega : t≤r w) hw).2.symm.trans hh.2

theorem selected (h : Guide f r b) (hc : Circuit f z k) :
    r z<k ∧ walk f z (r z)=some (b z) ∧ Claim f r (b z) k := by
  obtain ⟨hw,hr⟩ := endpoint h z
  have hi : r z<k := by
    by_cases ht : k≤r z
    · have := (descend h ht hc.2.1).1
      have := hc.1
      omega
    omega
  have ha := rotate hc hw
  obtain ⟨x,hx,hs,_⟩ := circuit_iff.mp ha
  have he : f (b z)=some (x 1) := hs ▸ hx 0
  have hb : Claim f r (b z) (r (x 1)+1) := ⟨hr,x 1,he,rfl⟩
  exact ⟨hi,hw,(length_unique (circuit h hb) ha) ▸ hb⟩

theorem selects_only (h : Guide f r b) (hc : Circuit f z k)
    (hw : walk f z i=some y) (hy : Claim f r y j) : y=b z ∧ j=k := by
  have hi := Nat.mod_lt i hc.1
  rw [Turns.loop_mod hc.2.1 i] at hw
  have hb := home h hy (back hc.2.1 (Nat.le_of_lt hi) hw)
  exact ⟨hb.symm,length_unique (circuit h hy) (rotate hc hw)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.move
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.back
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.rotate
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.length_unique
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.home
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.selected
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.selects_only
