import DavitTime
import DavitSlots

/-!
# The two remaining target counts

The target's q₂ cannot be five, even with pre-start visits
allowed. In the two-visit case the pivot differs from the
origin, whose lower-left neighbor already yielded two visits.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem cap (z : Span f r t u o p) (l : u=t+26) :
    profile f.toState u r p 2≤4 := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨x,w⟩ := dock z l
  rw [normalized,histogram]
  by_cases h : x=0
  · apply four (a:=t-1) (b:=t+3) (c:=t+19) (d:=t+23)
    intro i b g
    rcases slot z l w e b g with ⟨v,_⟩|⟨_,v⟩|v
    · rcases v with j|j
      · exact .inl j
      exact .inr (.inl j)
    · exact False.elim (v h)
    exact .inr (.inr v)
  apply four (a:=t+11) (b:=t+15) (c:=t+19) (d:=t+23)
  intro i b g
  rcases slot z l w e b g with ⟨_,v⟩|⟨v,_⟩|v
  · exact False.elim (h v)
  · rcases v with j|j
    · exact .inl j
    exact .inr (.inl j)
  exact .inr (.inr v)

theorem origin (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (w : Dock (viewed f.toState t r o) x) (e : Fresh (normalize r p f.toState) n)
    (k : histogram (normalize r p f.toState) n 2=2) : x≠0 := by
  intro d;subst x
  have m : place r o (-1,0)=place r p (Q 2) := by
    rw [exit z l w]
    exact chain _ _ rfl
  obtain ⟨j,v,b⟩ := z.first.site.last
  have c := step_back w.lamps.turns.2.2.1.atP
  exact Wake.separate e k ((here ..).mp (b.trans m)) ((here ..).mp (c.trans m))
    (by omega) (by omega)

#print axioms cap
#print axioms origin
end LangtonsAnt.Pigment.Davit
