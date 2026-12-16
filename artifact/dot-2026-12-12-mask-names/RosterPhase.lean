import RosterJoint

/-!
# The compatible launch residue and the read block at a retained seed's stamp
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def stampAt (m : List Bool) (k : Nat) :=
  let p := half m.length
  tick p k+(2*p-anchor m-1)

def wordAt (m : List Bool) (z : Nat × Nat) :=
  panel (run (chosen m z.1) (stampAt m z.2)) (tick (half m.length) z.2)

variable {s : State} {p k T d i r : Nat} {m : List Bool}

theorem residue (hk : 0<k) (p : Nat) : ∃ i<k, k∣p+i+1 := by
  let a := (p+1)%k
  have hh : a<k := Nat.mod_lt _ hk
  refine ⟨(k-a)%k,Nat.mod_lt _ hk,Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_right_comm p _ 1,Nat.add_mod_mod,←Nat.mod_add_mod]
  change (a+(k-a))%k=0
  rw [Nat.add_sub_of_le (by omega),Nat.mod_self]

theorem phase_time (hd : d<2*p) (hi : k∣p+i+1) (T : Nat) :
    ∃ j, first T d p i+(tick p k+(2*p-d-1))=T+tick p k*j := by
  obtain ⟨j,hj⟩ := hi
  refine ⟨j+1,?_⟩
  rw [Nat.mul_succ,show tick p k*j=tick p (k*j) by unfold tick;rw [Nat.mul_assoc],
    ←hj,tick_add,tick_add]
  unfold first launch
  rw [show tick p 1=2*p from Nat.mul_one _]
  omega

theorem word_length (m : List Bool) (r k : Nat) :
    (wordAt m (r,k)).length=tick (half m.length) k := panel_size _ _

theorem word_timed (h : (r,k)∈pool m) (hm : Primitive m) :
    Primitive (wordAt m (r,k)) ∧
      Timed (chosen m r) (stampAt m k) (wordAt m (r,k)) := by
  let P := tick (half m.length) k
  let t := stampAt m k
  let s := chosen m r
  have hp := shifted_least (pool_least h hm) t
  have he : readColor (run s t)=(fun i => readColor s (t+i)) := funext fun i => read_at _ _ _
  have hc : LeastReadPeriod P (readColor (run s t)) := by rwa [he]
  have hx : atBit (wordAt m (r,k))=readColor (run s t) := panel_exact hc.1 hc.2.1
  constructor
  · rw [Primitive,word_length,hx];exact hc
  intro n
  rw [hx,he]

/-- The same word can be read off the already certified first P colors. -/
theorem word_short (h : (r,k)∈pool m) :
    let s := chosen m r
    let P := tick (half m.length) k
    wordAt m (r,k)=reroot (panel s P) (stampAt m k) := by
  obtain ⟨_,_,_,_,hp,_⟩ := pool_sound h
  let s := chosen m r
  let P := tick (half m.length) k
  have hh : Timed s 0 (panel s P) := by
    intro i
    rw [Nat.zero_add]
    exact congrFun (panel_exact hp.positive hp.period).symm i
  have he := (hh.move (by rw [panel_size];exact hp.positive) (stampAt m k)).block
  rw [phase_size,panel_size,Nat.zero_add] at he
  exact he

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.residue
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.phase_time
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.word_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.word_timed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.word_short
