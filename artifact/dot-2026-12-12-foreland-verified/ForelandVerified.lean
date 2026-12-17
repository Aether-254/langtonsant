import ForelandContact
import ForelandDiagonal
import AxisTenTransfer

/-!
# Universal windows from one certified fresh-axis estimate

The only external non-symbolic result used here is the
existing 42-clock on a genuinely fresh eastern half-plane.
The initial state need not have finite support.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

namespace Verified

theorem eastern : EastClock := by
  intro u X h w N
  exact FreshPieces.Tenth.fresh_rate h w N

theorem signed (r : Direction) (H : Int) (l : i≤N)
    (a : ∀ t≤i, face r (run s t).pos≤H)
    (w : ∀ t<N, s.board (run s t).pos=true → face r (run s t).pos≤H) :
    21*(face r (run s N).pos-H)≤(N:Int)-i+cost 21 :=
  diagonal eastern r H l a w

theorem nearest (s : State) (l : i≤N) :
    (∃ j≤i, 42*box (run s j).pos (run s N).pos≤N-i+cost 42) ∨
    (∃ j<N, s.board (run s j).pos=true ∧
      42*box (run s j).pos (run s N).pos≤N-i+cost 42) :=
  contact eastern s l

theorem active (s : State) (N : Nat) :
    42*box s.pos (run s N).pos≤N+cost 42 ∨
    ∃ j<N, s.board (run s j).pos=true ∧ 42*box (run s j).pos (run s N).pos≤N+cost 42 :=
  origin eastern s N

theorem lifted (a : Scale F L) (g : Slope F) : Clock F L (cost L) :=
  a.clock g eastern

end Verified

#print axioms Verified.eastern
#print axioms Verified.signed
#print axioms Verified.nearest
#print axioms Verified.active
#print axioms Verified.lifted
end LangtonsAnt.Foreland
