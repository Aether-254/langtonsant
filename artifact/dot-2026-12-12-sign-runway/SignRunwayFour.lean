import SignTraceEcho

/-!
# Aligned edge returns at lag four cannot persist

Suppose a directed edge A→B recurs after four and eight moves, and
the corresponding A-visit recurs once more at twelve. The second
successor then returns after eight with no intervening visit. Both
incident arcs would repeat there, contradicting the flip law.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Double (s : State) (i d : Nat) :=
  Next s i (i+d) ∧ Next s (i+1) (i+1+d)

theorem Double.head (h : Double s i d) :
    (run s (i+1)).dir=(run s (i+1+d)).dir := by
  apply (incoming h.2 (by omega)).mp
  rw [show i+1-1=i by omega,show i+1+d-1=i+d by omega]
  exact Edge.ends.mpr ⟨h.1.same,by rw [show i+d+1=i+1+d by omega];exact h.2.same⟩

theorem Double.diverge (h : Double s i d) :
    node s (i+2)≠node s (i+d+2) := by
  intro he
  have hx : arc s (i+1)=arc s (i+1+d) :=
    Edge.ends.mpr ⟨h.2.same,by rw [show i+1+d+1=i+d+2 by omega];exact he⟩
  exact (outgoing h.2).mp hx h.head

theorem Double.rejoin (h : Double s i 4) (g : Double s (i+4) 4) :
    node s (i+2)=node s (i+10) := by
  have hx : (run s (i+1)).dir=(run s (i+9)).dir := h.head.trans g.head
  have hp : node s (i+1)=node s (i+9) := Eq.trans h.2.same g.2.same
  have hc : readColor s (i+1)=readColor s (i+9) := by
    have h₁ : readColor s (i+5)=(!readColor s (i+1)) := flipped h.2
    have h₂ : readColor s (i+9)=(!readColor s (i+5)) := flipped g.2
    rw [h₂,h₁,Bool.not_not]
  change move (node s (i+1)) (turn (readColor s (i+1)) (run s (i+1)).dir) =
    move (node s (i+9)) (turn (readColor s (i+9)) (run s (i+9)).dir)
  rw [hp,hx,hc]

theorem four (h : Double s i 4) (g : Double s (i+4) 4)
    (u : Double s (i+8) 4) : False := by
  have hn : Next s (i+2) (i+10) := by
    refine ⟨by omega,h.rejoin g,?_⟩
    intro j hj hk he
    have := Wall.clock he
    have hx : node s (i+6)=node s (i+2) := by rw [←show j=i+6 by omega];exact he
    exact h.diverge hx.symm
  have hb : node s (i+1)=node s (i+9) := Eq.trans h.2.same g.2.same
  have ht : node s (i+4)=node s (i+12) := Eq.trans g.1.same u.1.same
  have hd := forced (s:=s) (i:=i+2) (j:=i+10) hn.same ht
  rcases exactly_one hn (by omega) with ⟨_,he⟩|⟨_,he⟩
  · exact he (Edge.ends.mpr ⟨hn.same,hd⟩)
  exact he (Edge.ends.mpr ⟨hb,hn.same⟩)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
