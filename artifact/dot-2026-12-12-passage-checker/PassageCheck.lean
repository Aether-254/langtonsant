import FinitePassage
import FiniteAnt

/-!
Executable, kernel-proved sound checker of a candidate pair of fresh cuts.
It records both stacks in one trajectory pass, rather than recomputing
the prefix at every time. A positive result certifies the exact drift.
-/
namespace LangtonsAnt.FinitePassage

structure Observation where
  state : FiniteState
  left : List Int
  right : List Int
deriving Repr

def pushCross (X : Int) (p q : Point) (ws : List Int) : List Int :=
  if p.1 < X ∧ X ≤ q.1 then weight q :: ws else ws

def observe (s : FiniteState) (X Y : Int) : Nat → Observation
  | 0 => ⟨s, [], []⟩
  | n+1 =>
    let a := observe s X Y n
    let b := a.state.step
    ⟨b, pushCross X a.state.pos b.pos a.left, pushCross Y a.state.pos b.pos a.right⟩

theorem observe_spec (s : FiniteState) (X Y : Int) (N : Nat) :
    (observe s X Y N).state = s.run N ∧
    (observe s X Y N).left = stack X s.toState N ∧
    (observe s X Y N).right = stack Y s.toState N := by
  induction N with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hs,hl,hr⟩ := ih
    simp only [observe,FiniteState.run,hs,hl,hr,pushCross,stack,EastExcursionReplay.height,← FiniteState.toState_run]
    exact ⟨trivial,rfl,rfl⟩

def freshTest (s : FiniteState) (X : Int) : Bool :=
  decide (s.pos.1 < X) && s.black.all (fun p => decide (p.1 < X))

theorem freshTest_iff (s : FiniteState) (X : Int) :
    freshTest s X = true ↔ s.pos.1 < X ∧
      (∀ p : Point, X ≤ p.1 → s.toState.board p = false) := by
  simp only [freshTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hw⟩
    refine ⟨h,fun p hp => ?_⟩
    change decide (p ∈ s.black) = false
    apply decide_eq_false
    intro hn
    have := hw p hn
    omega
  · rintro ⟨h,hw⟩
    refine ⟨h,fun p hp => ?_⟩
    by_cases hh : p.1 < X
    · exact hh
    have hn : X ≤ p.1 := by omega
    have he := hw p hn
    change decide (p ∈ s.black) = false at he
    simp [hp] at he

def checkPair (s : FiniteState) (X Y H J : Int) (N : Nat) : Bool :=
  let a := observe s X Y N
  freshTest s X && decide (X < Y) && decide (Y ≤ a.state.pos.1) &&
    ((a.left.map (fun h => h-H)) == (a.right.map (fun h => h-J)))

theorem checkPair_sound {s : FiniteState} {X Y H J : Int} {N : Nat}
    (h : checkPair s X Y H J N = true) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧
      HighwayFrom s.toState u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s.toState (u+k+P) = readColor s.toState (u+k) := by
  simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hf,hXY⟩,hy⟩,hk⟩ := h
  obtain ⟨hp,hw⟩ := (freshTest_iff s X).1 hf
  obtain ⟨hd,hl,hr⟩ := observe_spec s X Y N
  rw [hd] at hy
  have hend : Y ≤ (run s.toState N).pos.1 := by
    rw [← FiniteState.toState_run]
    exact hy
  rw [hl,hr] at hk
  exact finite_passage_shift hp hXY hw hend hk

def checkCenteredPair (s : FiniteState) (X Y : Int) (N : Nat) : Option (Int × Int) :=
  let a := observe s X Y N
  let h := a.left.getLast?.getD 0
  let j := a.right.getLast?.getD 0
  if freshTest s X && decide (X < Y) && decide (Y ≤ a.state.pos.1) &&
      ((a.left.map (fun x => x-h)) == (a.right.map (fun x => x-j))) then some (h,j)
    else none

theorem checkCenteredPair_sound {s : FiniteState} {X Y H J : Int} {N : Nat}
    (h : checkCenteredPair s X Y N = some (H,J)) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧
      HighwayFrom s.toState u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s.toState (u+k+P) = readColor s.toState (u+k) := by
  simp only [checkCenteredPair] at h
  split at h
  · rename_i hgood
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact checkPair_sound hgood
  · contradiction

#print axioms observe_spec
#print axioms checkPair_sound
#print axioms checkCenteredPair_sound

end LangtonsAnt.FinitePassage
