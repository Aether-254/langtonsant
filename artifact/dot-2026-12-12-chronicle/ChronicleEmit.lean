import ChronicleModel

/-!
# A causal expansion of any discovery sequence

Predict on returns, consume exactly the next discovery bit on
a new site. Every output prefix has a realization. Their normalized
union gives a single realizing state, with no support restriction.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger Fuse Scribe
set_option maxHeartbeats 0
variable {s t : State} {z : Stream} {n : Nat}

def chooseBit (s : State) (n : Nat) (z : Stream) : Bool :=
  if fresh s n then z (total s n) else readColor s n

def emit (z : Stream) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let xs := emit z n
    xs ++ [chooseBit (model xs).toState n z]

def expand (z : Stream) : Stream :=
  fun i => chooseBit (model (emit z i)).toState i z

theorem emitted (z : Stream) (n : Nat) : word (expand z) n=emit z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.range (n+1)).map (expand z)=_
    rw [List.range_succ,List.map_append,List.map_singleton]
    unfold word at ih
    rw [ih]
    rfl

theorem extend (s : State) (n : Nat) (z : Stream) :
    ∃ t : State, Same t s n ∧ readColor t n=chooseBit s n z := by
  unfold chooseBit
  split
  · rename_i flag
    have a := fresh_iff.mp flag
    let p := (run s n).pos
    let b := z (total s n)
    let t := { s with board := fun q => if q=p then b else s.board q }
    have e : Same t s n := by
      apply (cylinder (s:=t) (t:=s) rfl rfl).mpr
      intro i h
      exact ite_eq_right (a i h)
    have f := (synced e).mpr a
    have r := (route (s:=t) (t:=s) rfl rfl e).1
    refine ⟨t,e,?_⟩
    rw [f.untoggled,r]
    exact ite_eq_left rfl
  exact ⟨s,fun _ _ => rfl,rfl⟩

theorem build (z : Stream) (n : Nat) : Valid (expand z) n := by
  induction n with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    let s := (model (emit z n)).toState
    have a : tape s n=emit z n := by
      have h := word_eq.mpr ih
      unfold trace board at h
      rw [emitted] at h
      exact h
    obtain ⟨t,p,r⟩ := extend s n z
    apply valid_of_near (s:=t)
    apply word_eq.mp
    rw [emitted]
    change tape t (n+1)=_
    rw [Gloss.tape_succ,tape_eq.mpr p,a,r]
    rfl

theorem physical (z : Stream) : Physical (expand z) :=
  physical_iff.mpr (build z)

theorem output (e : readColor s=expand z) : Follows s z := by
  intro i a
  have p : Same (model (emit z i)).toState s i := by
    have h := actual s i
    unfold Valid trace board at h
    rw [show word (readColor s) i=emit z i from (congrArg (fun x => word x i) e).trans
        (emitted z i)] at h
    exact h
  rw [e,expand,chooseBit,ite_eq_left (fresh_iff.mpr ((synced p).mpr a)),count_eq p]

theorem represents : readColor s=expand z ↔ Follows s z := by
  refine ⟨output,?_⟩
  intro a
  obtain ⟨t,e⟩ := physical z
  exact ((equality a (output e)).mpr rfl).trans e

theorem injective {w : Stream} (e : expand z=expand w) : z=w := by
  obtain ⟨s,h⟩ := physical z
  exact (equality (output h) (output (h.trans e))).mp rfl

#print axioms emitted
#print axioms extend
#print axioms build
#print axioms physical
#print axioms output
#print axioms represents
#print axioms injective
end LangtonsAnt.Pigment.Chronicle
