import AdaptiveGain
import RootSearch

/-!
# Choosing a retrospective patch from a finite trace

At most m entries are selected from the positions seen so far.
Repetitions are harmless. Erasing all unobserved entries preserves
the objective, so this finite choice is exact for arbitrary lists.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)

variable {A W : List Point} {m a b K : Nat} {P : List Point → Bool}

def pick (W : List Point) : Nat → (List Point → Bool) → Bool
  | 0, P => P []
  | m+1, P => P [] || W.any (fun z => pick W m (fun A => P (z::A)))

theorem pick_iff :
    pick W m P=true ↔ ∃ A, A.length≤m ∧ A⊆W ∧ P A=true := by
  induction m generalizing P with
  | zero => simp [pick]
  | succ m ih =>
    rw [pick,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (hh|⟨p,hp,he⟩)
      · exact ⟨[],by simp,by simp,hh⟩
      · obtain ⟨A,ha,hs,hh⟩ := ih.mp he
        exact ⟨p::A,by simpa using ha,List.cons_subset.mpr ⟨hp,hs⟩,hh⟩
    · rintro ⟨_|⟨p,A⟩,ha,hs,hh⟩
      · exact Or.inl hh
      · obtain ⟨hp,he⟩ := List.cons_subset.mp hs
        exact Or.inr ⟨p,hp,ih.mpr ⟨A,by simpa using ha,he,hh⟩⟩

def hits (W A : List Point) := (W.filter (fun p => decide (p∈A))).length

theorem hits_crop (W A : List Point) :
    hits W (A.filter (fun p => decide (p∈W))) = hits W A := by
  unfold hits
  apply congrArg List.length
  apply List.filter_congr
  intro p hp
  simp [hp]

def alarm (m a b K : Nat) (W : List Point) :=
  pick W m (fun A => decide (b*W.length+K<a*hits W A))

theorem alarm_iff :
    alarm m a b K W=true ↔ ∃ A, A.length≤m ∧ b*W.length+K<a*hits W A := by
  rw [alarm,pick_iff]
  constructor
  · rintro ⟨A,ha,_,he⟩
    exact ⟨A,ha,of_decide_eq_true he⟩
  · rintro ⟨A,ha,he⟩
    refine ⟨A.filter (fun p => decide (p∈W)),Nat.le_trans (List.length_filter_le _ _) ha,?_,?_⟩
    · intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    · rw [hits_crop]
      exact decide_eq_true he

theorem advance (W A : List Point) (s : State) (t : Nat) :
    hits (s.pos::W) A + inside A (step s) t = hits W A + inside A s (t+1) := by
  unfold hits inside
  rw [Mouth.tally_step]
  by_cases h : s.pos∈A <;> simp [h] <;> omega

end LangtonsAnt.RangePower.Root.Adaptive
