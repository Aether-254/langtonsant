import QuietCountBit

/-!
# Matched endpoint counts and poses, different intermediate counts

Initially white versus initially black just at the origin,
both starting north at the origin. The observations at times 5
and 10 have the same hue count vectors and even the same head
positions and headings. Their Hamming distances at time 6
are different.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode
open RangePower.Root.Phase (Hue)
open RankUnion (origin)
open XorArea (support)
noncomputable section

abbrev Pose := Point × Direction

structure Dossier where
  earlier : Nat
  later : Nat
  clock : Clock
  before : Counts
  after : Counts
  poseA : Pose
  poseB : Pose

def pose (s : State) (k : Nat) : Pose := ((run s k).pos,(run s k).dir)

def record (s : State) (a z : Nat) : Dossier :=
  ⟨a,z,origin s,counts s a,counts s z,pose s a,pose s z⟩

def white : FiniteState := ⟨[],(0,0),.north⟩
def black : FiniteState := ⟨[(0,0)],(0,0),.north⟩

theorem same :
    counts white.toState 5=counts black.toState 5 ∧
      counts white.toState 10=counts black.toState 10 := by
  constructor <;> funext C <;> obtain ⟨a,b⟩ := C <;> cases a <;> cases b <;> decide

theorem indistinguishable :
    record white.toState 5 10=record black.toState 5 10 := by
  have ha : pose white.toState 5=pose black.toState 5 := by decide
  have hz : pose white.toState 10=pose black.toState 10 := by decide
  rw [record,record,same.1,same.2,ha,hz]
  rfl

theorem difference :
    hit white.toState 5=false ∧ hit black.toState 5=true ∧
    (support white.toState 6).length=4 ∧ (support black.toState 6).length=2 := by decide

theorem ambiguity (predict : Dossier → Nat → Nat) :
    ∃ f : FiniteState, predict (record f.toState 5 10) 6≠(support f.toState 6).length := by
  by_cases he : predict (record white.toState 5 10) 6=(support white.toState 6).length
  · refine ⟨black,?_⟩
    rw [←indistinguishable,he,difference.2.2.1,difference.2.2.2]
    decide
  exact ⟨white,he⟩

end
end LangtonsAnt.BlackCountBound.Sluice.HueDecode
