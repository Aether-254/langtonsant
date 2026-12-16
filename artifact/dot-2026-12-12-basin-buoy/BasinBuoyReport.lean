import BasinBuoyPay

/-!
# Query bounds for a maximal exposed diagonal contact interval

The stronger result requires both missing endpoints and the
extended rim. Jetty's weaker three- and four-row prices do not.
The singleton has a separate charge of nine in the enlarged box.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Gulf Pier Jetty Cone

def Lower (s : State) (q : Bool) (x r : Int) (m : Nat) : Prop :=
  (∀ t, x≤t → t<x+m → At s q t (r-t)) ∧ ¬At s q (x-1) (r-(x-1)) ∧
    ¬At s q (x+m) (r-(x+m))

def price (m : Nat) := if m=1 then 9 else 8*m-1

variable {s : State} {q : Bool} {x r A a X y : Int} {m : Nat}

theorem Line.core (u : Line s q x r m) (h : 2≤m) :
    Credit (7*m-2) (Box s q x r m 2) := by
  rw [show 7*m-2=m+(3*m-1)+(3*m-1) by omega]
  apply Credit.join (u.even (u.third h)) (u.chain.second h)
  · intro i p;unfold EvenLayer at p;unfold Box;omega
  · intro i p;unfold Box;omega
  intro i p v
  unfold EvenLayer at p;omega

theorem Line.box (u : Line s q x r m) (h : 1≤m) :
    Credit (price m) (Box s q x r (m+1) 3) := by
  by_cases e : m=1
  · subst m
    exact u.pay h u.single
  have p := u.pay h (u.third (by omega))
  simp only [price,e,ite_false]
  rw [show 8*m-1=m+(3*m-1)+(m+(3*m-1)+1) by omega]
  exact p

theorem Line.span (u : Line s q x r m) (h : 1≤m) :
    ∃ i j, Box s q x r (m+1) 3 i ∧ Box s q x r (m+1) 3 j ∧ i+price m≤j+1 :=
  (u.box h).span (by unfold price;split <;> omega)

theorem western (w : Inlet.Wall s q X y) (hs : s.pos.1<x-1) (hc : Clear s (x-1))
    (he : x+m<X) (v : Lower s q x (X+y+2) m) : Line s q x (X+y+2) m := by
  refine ⟨⟨hs,hc,?_,v.1⟩,v.2.1,v.2.2,?_,?_⟩
  · intro t _ hu p;have := w (by omega) p;omega
  · intro p;have := w (by omega) p;omega
  intro p;have := w he p;omega

theorem breach (b : Reed.Breach s q A a X y) (ht : Thin s 11)
    (hl : A≤x-2) (he : x+m<X) (v : Lower s q x (X+y+2) m) :
    Line s q x (X+y+2) m := by
  have := b.side
  refine ⟨⟨by omega,fun p hp => b.blank p (by omega),?_,v.1⟩,v.2.1,v.2.2,?_,?_⟩
  · intro t l u p;have := b.charge ht (by omega) (by omega) p;omega
  · intro p;have := b.charge ht hl (by omega) p;omega
  intro p;have := b.charge ht (by omega) he p;omega

end LangtonsAnt.Basin.Buoy
