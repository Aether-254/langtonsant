import TurnAcross

/-!
# Exact k-vertex cycles and their labelled orbits
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

def Visit (m : List Bool) (z y : Nat) := ∃ i, walk (advance m) z i=some y

def Family (m : List Bool) (z k y : Nat) :=
  Accept m y k ∧ ∃ i, label m y k=reroot (label m z k) (m.length*i)

variable {m : List Bool} {f : Nat → Option Nat} {x : Nat → Nat} {k z y i j : Nat}

theorem loop_mod (h : walk f z k=some z) (n : Nat) :
    walk f z n=walk f z (n%k) := by
  have he := split_walk f z (k*(n/k)) (n%k)
  rw [Nat.div_add_mod,repeat_walk h,Option.bind_some] at he
  exact he

theorem no_early_tie (hx : Path f x) (hk : First x k) (hi : i<j) (hj : j<k) :
    x i≠x j := by
  intro he
  have ht := propagate hx he (k-j)
  rw [Nat.add_sub_of_le (by omega : j≤k),hk.2.1] at ht
  have := hk.2.2 (i+(k-j)) (by omega) ht
  omega

theorem path_mod (hx : Path f x) (hk : First x k) (i j : Nat) :
    x i=x j ↔ i%k=j%k := by
  have hs (n : Nat) : x n=x (n%k) := by
    have hh := loop_mod ((first_iff hx k).mpr hk).2.1 n
    rw [follows_walk hx,follows_walk hx] at hh
    exact Option.some.inj hh
  rw [hs i,hs j]
  constructor
  · intro he
    have hi := Nat.mod_lt i hk.1
    have hj := Nat.mod_lt j hk.1
    by_cases h : i%k=j%k
    · exact h
    by_cases hle : i%k<j%k
    · exact (no_early_tie hx hk hle hj he).elim
    exact (no_early_tie hx hk (by omega : j%k<i%k) hi he.symm).elim
  exact congrArg x

theorem walk_label (hm : Primitive m) (hz : Accept m z k) (i y : Nat) :
    walk (advance m) z i=some y ↔
    Accept m y k ∧ label m y k=reroot (label m z k) (tick (half m.length) i) := by
  refine ⟨carry hm hz,?_⟩
  rintro ⟨hy,he⟩
  obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hz.1
  obtain ⟨ha,hb⟩ := around hm hx hz i
  rw [follows_walk hx,(injective hm ha hy (hb.trans he.symm)).1]

theorem visit_iff (hm : Primitive m) (hz : Accept m z k) :
    Visit m z y ↔ Accept m y k ∧
      ∃ i, label m y k=reroot (label m z k) (tick (half m.length) i) := by
  simp only [Visit,walk_label hm hz,exists_and_left]

theorem sized (hz : Accept m z k) :
    ∃ x : Nat → Nat, x 0=z ∧ Path (advance m) x ∧
      (∀ i j, x i=x j ↔ i%k=j%k) ∧ (∀ y, Visit m z y ↔ ∃ i<k, x i=y) := by
  obtain ⟨x,hx,rfl,hf⟩ := circuit_iff.mp hz.1
  refine ⟨x,rfl,hx,path_mod hx hf,fun y => ?_⟩
  constructor
  · rintro ⟨j,hj⟩
    rw [loop_mod hz.1.2.1 j,follows_walk hx] at hj
    exact ⟨j%k,Nat.mod_lt _ hf.1,Option.some.inj hj⟩
  rintro ⟨i,_,rfl⟩
  exact ⟨i,follows_walk hx i⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.loop_mod
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.no_early_tie
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.path_mod
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.walk_label
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.visit_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Turns.sized
