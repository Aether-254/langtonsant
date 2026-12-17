import BallastModel
import KeelsonLocal

/-!
# A weighted tariff on a single record or pair

The admissibility premise and successor prices are local
in a single fixed chart, above one threshold K. Their global
origin is separate from the following accounting.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

structure Rule (f : FiniteState) (K : Nat) : Prop where
  high : 2*(radius f:Int)+3≤K
  eligible : ∀ {r t u o p}, (K:Int)<Bight.level r o → Span f r t u o p →
    Keelson.Eligible t u
  receipt : ∀ {r t u v o p q}, (K:Int)<Bight.level r o →
    Span f r t u o p → u<t+28 → Span f r u v p q →
    Jib.Bare f.toState u r p ∧ (u=t+20 → u+36≤v)

theorem Rule.one (a : Rule f K) (h : (K:Int)<Bight.level r o)
    (z : Span f r t u o p) : score r p-score r o≤(u:Int)-t+8 := by
  have w := Keelson.floor z (a.eligible h z)
  have b := z.rise
  unfold score;omega

theorem Rule.two (a : Rule f K) (h : (K:Int)<Bight.level r o)
    (z : Span f r t u o p) (m : u<t+28) (w : Span f r u v p q) :
    score r q-score r o≤(v:Int)-t := by
  obtain ⟨b,g⟩ := a.receipt h z m w
  have e := Keelson.pair z (a.eligible h z) m w b g
  have j := z.rise
  have k := w.rise
  unfold score;omega

#print axioms Rule.one
#print axioms Rule.two
end LangtonsAnt.Pigment.Ballast
