import ChronicleGate

/-!
# The complete physical read tree

A legal word has exactly two children at a new site and exactly
one child at a return. The list of all children is a permutation
of the next dictionary, with no duplicate words.
-/
namespace LangtonsAnt.Pigment.Prism
open Strata Ledger Fuse Scribe Chronicle
set_option maxHeartbeats 0
variable {xs ys : List Bool} {n : Nat}

def tree (n : Nat) := Gloss.dictionary n n

def span (xs : List Bool) := total (model xs).toState xs.length

def dark (xs : List Bool) := (model xs).black.length

def openBit (xs : List Bool) := fresh (model xs).toState xs.length

def children (xs : List Bool) :=
  if openBit xs then [xs++[false],xs++[true]] else [xs++[guess xs]]

theorem tree_iff : xs∈tree n ↔ ∃ s : State, tape s n=xs := by
  constructor
  · intro a
    obtain ⟨f,_,e⟩ := Gloss.at_most.mp a
    exact ⟨f.toState,e⟩
  rintro ⟨s,rfl⟩
  exact listed ⟨s,rfl⟩ n

theorem width (a : xs∈tree n) : xs.length=n := by
  obtain ⟨s,rfl⟩ := tree_iff.mp a
  simp [tape]

theorem unique (n : Nat) : (tree n).Nodup := Gloss.unique _ _

theorem bit (s : State) (n : Nat) : openBit (tape s n)=true ↔ First s n := by
  unfold openBit
  rw [show (tape s n).length=n by simp [tape]]
  exact start_actual

theorem length (s : State) (n : Nat) : span (tape s n)=total s n := by
  unfold span
  rw [show (tape s n).length=n by simp [tape]]
  exact size_actual _ _

theorem ink (s : State) (n : Nat) : dark (tape s n)=loss online s n :=
  cost _ _

theorem limits (a : xs∈tree n) : dark xs≤span xs ∧ span xs≤n := by
  obtain ⟨s,rfl⟩ := tree_iff.mp a
  rw [length,ink,forced_cost (reads s)]
  refine ⟨?_,pace _ _⟩
  unfold charge
  exact Nat.le_trans List.count_le_length (by simp [word])

theorem step (s : State) (n : Nat) : tape s (n+1)∈children (tape s n) := by
  rw [Gloss.tape_succ,children]
  split
  · cases readColor s n <;> simp
  rename_i a
  have h := forced (fun r : First s n => a ((bit s n).mpr r))
  rw [←h]
  exact List.mem_cons_self ..

theorem legal (a : xs∈tree n) (h : ys∈children xs) : ys∈tree (n+1) := by
  obtain ⟨s,rfl⟩ := tree_iff.mp a
  rw [children] at h
  split at h
  · rename_i g
    have b := fresh_iff.mpr ((bit s n).mp g)
    have u (c : Bool) : tape s n++[c]∈tree (n+1) := by
      obtain ⟨t,v,e⟩ := extend s n (fun _ => c)
      rw [chooseBit,ite_eq_left b] at e
      exact tree_iff.mpr ⟨t,by rw [Gloss.tape_succ,tape_eq.mpr v,e]⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact u _
  rename_i g
  have e := forced (fun r : First s n => g ((bit s n).mpr r))
  obtain rfl := List.mem_singleton.mp h
  exact tree_iff.mpr ⟨s,by rw [Gloss.tape_succ,←e];rfl⟩

theorem parent (h : ys∈children xs) : ∃ b : Bool, ys=xs++[b] := by
  rw [children] at h
  split at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with g|g
    · exact ⟨_,g⟩
    exact ⟨_,g⟩
  exact ⟨_,List.mem_singleton.mp h⟩

theorem nodup (xs : List Bool) : (children xs).Nodup := by
  unfold children
  split <;> simp

theorem family (n : Nat) : ((tree n).flatMap children).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => nodup _,(unique n).imp ?_⟩
  intro xs ys e a p b q r
  obtain ⟨u,rfl⟩ := parent p
  obtain ⟨v,rfl⟩ := parent q
  exact e (List.append_inj_left' r rfl)

theorem level (n : Nat) : ((tree n).flatMap children).Perm (tree (n+1)) := by
  apply List.perm_iff_count.mpr
  intro ys
  rw [(family n).count,(unique (n+1)).count]
  have b : ys∈(tree n).flatMap children ↔ ys∈tree (n+1) := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨_,a,h⟩
      exact legal a h
    intro a
    obtain ⟨s,rfl⟩ := tree_iff.mp a
    exact ⟨_,tree_iff.mpr ⟨s,rfl⟩,step s n⟩
  simp only [b]

#print axioms tree_iff
#print axioms limits
#print axioms step
#print axioms legal
#print axioms family
#print axioms level
end LangtonsAnt.Pigment.Prism
