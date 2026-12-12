import PassageCheck
import PackedAnt

namespace LangtonsAnt.FinitePassage

structure PackedObservation where
  state : PackedState
  left : List Int
  right : List Int

/-- A single-pass certified computation; crossing the packed window is an
explicit failure, never a boundary rule. -/
def observePacked (s : PackedState) (X Y : Int) : Nat → Option PackedObservation
  | 0 => some ⟨s,[],[]⟩
  | n+1 => do
    let a ← observePacked s X Y n
    if InBox a.state.pos then
      let b := a.state.step
      pure ⟨b, pushCross X a.state.pos b.pos a.left, pushCross Y a.state.pos b.pos a.right⟩
    else none

theorem observePacked_spec {s : PackedState} {X Y : Int} {N : Nat} {a : PackedObservation}
    (h : observePacked s X Y N = some a) :
    a.state.toState = run s.toState N ∧
      a.left = stack X s.toState N ∧ a.right = stack Y s.toState N := by
  induction N generalizing a with
  | zero =>
    change some (⟨s,[],[]⟩ : PackedObservation) = some a at h
    cases Option.some.inj h
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    cases he : observePacked s X Y n with
    | none => simp [observePacked,he] at h
    | some a' =>
      by_cases hp : InBox a'.state.pos
      · simp [observePacked,he,hp] at h
        subst a
        obtain ⟨hs,hl,hr⟩ := ih he
        have hstep := a'.state.toState_step hp
        rw [hs,← run_succ] at hstep
        refine ⟨hstep, ?_, ?_⟩
        · unfold pushCross stack EastExcursionReplay.height
          rw [← hs,← hstep,hl]
          rfl
        · unfold pushCross stack EastExcursionReplay.height
          rw [← hs,← hstep,hr]
          rfl
      · simp [observePacked,he,hp] at h

def checkPackedPair (s : PackedState) (X Y H J : Int) (N : Nat) : Bool :=
  match observePacked s X Y N with
  | none => false
  | some a =>
    decide (s.pos.1 < X) && decide (X < Y) && decide (Y ≤ a.state.pos.1) &&
      ((a.left.map (fun h => h-H)) == (a.right.map (fun h => h-J)))

theorem checkPackedPair_sound {s : PackedState} {X Y H J : Int} {N : Nat}
    (hw : ∀ p : Point, X ≤ p.1 → s.toState.board p = false)
    (h : checkPackedPair s X Y H J N = true) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧
      HighwayFrom s.toState u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s.toState (u+k+P) = readColor s.toState (u+k) := by
  cases he : observePacked s X Y N with
  | none => simp [checkPackedPair,he] at h
  | some a =>
    simp only [checkPackedPair,he,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hf,hXY⟩,hy⟩,hk⟩ := h
    obtain ⟨hd,hl,hr⟩ := observePacked_spec he
    rw [hl,hr] at hk
    have ht := congrArg (fun st : State => st.pos.1) hd
    exact finite_passage_shift hf hXY hw (ht ▸ hy) hk

def southBlank : PackedState := ⟨0,(0,0),.south⟩

def exampleCells : List Point :=
  [(3,-1),(3,1),(5,1),(2,2),(1,0),(6,2),(-1,-1),(4,2),(3,0),(5,0),(5,3),
    (0,-1),(0,-2),(6,1),(4,-1),(3,2),(4,1),(5,2),(4,4),(0,0),(1,1),(2,0),(1,-2)]

def passageSeed : PackedState :=
  ⟨exampleCells.foldl (fun z p => z ||| 2^bitIndex p) 0, (0,0), .west⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem example_check : checkPackedPair passageSeed 7 9 6 6 418 = true := by
  decide +kernel

def smallFiniteSeed : FiniteState := ⟨exampleCells, (0,0), .west⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_example_check : checkPair smallFiniteSeed 7 9 6 6 418 = true := by
  decide +kernel

theorem finite_example_translates :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ 418 ∧ HighwayFrom smallFiniteSeed.toState u P (2,-2) ∧
      ∀ k, readColor smallFiniteSeed.toState (u+k+P) = readColor smallFiniteSeed.toState (u+k) :=
  checkPair_sound (s := smallFiniteSeed) (X := 7) (Y := 9) (H := 6) (J := 6) finite_example_check

/-- An optional executable demonstration on the blank board, with the
initial heading rotated by a half-turn. Its output is not a kernel theorem. -/
def blankExampleCheck : Bool :=
  checkPackedPair southBlank 20 22 13 17 10391

#print axioms observePacked_spec
#print axioms checkPackedPair_sound
#print axioms example_check
#print axioms finite_example_check
#print axioms finite_example_translates
end LangtonsAnt.FinitePassage
