import BeamTrace

/-!
# A quadratic-exponent cutoff from the finite read history alone
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Corner.Tip

def budget (q : Nat) := 2^memory q

def samples (q : Nat) := budget q+depth q

def word (s : State) (q i : Nat) :=
  pack (fun r => readColor s (tick q i+r)) (List.range (memory q))

variable {s : State} {q i j : Nat}

theorem word_lt (s : State) (q i : Nat) : word s q i<budget q := by
  unfold word budget
  have h := pack_lt (fun r => readColor s (tick q i+r)) (List.range (memory q))
  rwa [List.length_range] at h

theorem same_of_word (h : word s q i=word s q j) : Same s q i j :=
  fun r hr => pack_unique h r (List.mem_range.mpr hr)

theorem duplicate (s : State) (q : Nat) :
    ∃ i j, i<j ∧ j≤budget q ∧ word s q i=word s q j :=
  repeat_index (fun i _ => word_lt s q i)

theorem Posts.pump (h : Posts s q (samples q)) (hq : 0<q) :
    ∃ i k : Nat, 0<k ∧ i+k≤budget q ∧
      ∃ w : Point, ↑k≤w.1 ∧ HighwayFrom s (tick q i) (tick q k) w ∧
        ∀ r, readColor s (tick q i+r)=readColor s (tick q i+r+tick q k) := by
  obtain ⟨i,j,hi,hj,he⟩ := duplicate s q
  obtain ⟨hv,hh,hr⟩ := h.lock hq hi (by unfold samples;omega) (same_of_word he)
  exact ⟨i,j-i,by omega,by omega,_,hv,hh,hr⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.word_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.same_of_word
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.duplicate
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Posts.pump
