import PigmentShared
import PaletteVerified

/-!
# Certified bare-board test

Only black coordinates are inputs to `flag`. The finite positive
criterion additionally requires a genuine later board of the given
start, with twice the starting radius bounded by the radius of the
displayed black set. No negative finite-time criterion is claimed.
-/
namespace LangtonsAnt.Pigment.Verified
open Palette
variable {s t : State} {ps : List Point}

theorem positive (seen : Appears s ps) (small : Fits s (extent ps))
    (yes : flag ps=true) : EventuallyStandard s :=
  board_positive Palette.Verified.route seen small yes

theorem witness (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ ps : List Point, Appears s ps ∧ Fits s (extent ps) ∧
      flag ps=true :=
  board_witness Palette.Verified.route hf

theorem stabilizes (hf : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps →
      (flag ps=true ↔ EventuallyStandard s) :=
  board_limit Palette.Verified.route hf

theorem finite (f : FiniteState) :
    ∃ N, ∀ n≥N, (flag (f.run n).black=true ↔ EventuallyStandard f.toState) :=
  flag_limit Palette.Verified.route f

theorem shared (hs : FiniteSupport s.board) (ht : FiniteSupport t.board)
    (h : ∀ K, ∃ n≥K, ∃ m≥K, (run s n).board=(run t m).board) :
    EventuallyStandard s ↔ EventuallyStandard t :=
  common Palette.Verified.route hs ht h

theorem reduction :
    HighwayConjecture ↔
      ∀ s : State, FiniteSupport s.board →
        ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps → flag ps=true :=
  board_reduction Palette.Verified.route

#print axioms positive
#print axioms witness
#print axioms stabilizes
#print axioms finite
#print axioms shared
#print axioms reduction
end LangtonsAnt.Pigment.Verified
