import FrameLimit
import FrameWitness
import PaletteVerified

/-!
# Certified headless classification on the outer frame

The test sees only the 18 outermost rows and columns of the black
bounding rectangle. The support may be sparse and the head is not
given. Eventual correctness does not supply a finite negative test.
A positive needs a genuine frame on the orbit together with the
explicit initial radius condition. The smaller oriented witness
also requires that no active black points are omitted.
-/
namespace LangtonsAnt.Pigment.Frame.Verified
open Palette
variable {s t : State} {ps : List Point}

theorem positive (seen : ShownLater s ps) (old : Fits s (extent ps))
    (yes : seek ps=true) : EventuallyStandard s :=
  Frame.positive Palette.Verified.route seen old yes

theorem witness (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ ps, ShownLater s ps ∧ Fits s (extent ps) ∧ seek ps=true :=
  Frame.witness Palette.Verified.route hs

theorem stabilizes (hs : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run s n).board ps →
      (seek ps=true ↔ EventuallyStandard s) :=
  Frame.stabilizes Palette.Verified.route hs

theorem trimmed (hs : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps →
      (seek (crop ps)=true ↔ EventuallyStandard s) :=
  Frame.trimmed Palette.Verified.route hs

theorem transfer (hs : FiniteSupport s.board) (ht : FiniteSupport t.board)
    (a : EventuallyStandard s) :
    ∃ N, ∀ n≥N, ∀ ps, Displays (run s n).board ps → ShownLater t ps → EventuallyStandard t :=
  Frame.transfer Palette.Verified.route hs ht a

theorem common (hs : FiniteSupport s.board) (ht : FiniteSupport t.board)
    (h : ∀ K, ∃ n≥K, ∃ m≥K, ∃ ps,
      Displays (run s n).board ps ∧ Displays (run t m).board ps) :
    EventuallyStandard s ↔ EventuallyStandard t :=
  Frame.common Palette.Verified.route hs ht h

theorem tile_witness (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n r a b, Witness s n r a b :=
  Frame.tile_witness Palette.Verified.route hs

theorem bounded (hs : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n r ps, ps.length≤275 ∧
      Patch (rotateState r (run s n)).board ps ∧ Fits s (extent ps) ∧ sight ps=true :=
  Frame.bounded Palette.Verified.route hs

#print axioms positive
#print axioms witness
#print axioms stabilizes
#print axioms trimmed
#print axioms transfer
#print axioms common
#print axioms tile_witness
#print axioms bounded
end LangtonsAnt.Pigment.Frame.Verified
