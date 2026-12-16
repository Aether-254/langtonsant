import MastWindow

/-!
# Either a local SILL opening or an amortized rate of 24

The only gate used here is SILL at a short-gap successor.
A train ending off target with no such opening consists of an
on-target prefix followed by a single 20-update gap.
-/
namespace LangtonsAnt.Pigment.Skeg
open Inlet Tack Palette
set_option maxHeartbeats 780000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {t u v w : Nat}

def Opening (f : FiniteState) (r : Direction) (t v : Nat) :=
  ∃ i j x y, t≤i ∧ j≤v ∧ Span f r i j x y ∧ j<i+24 ∧ Sill.Vacant f.toState j r y

theorem Opening.more (h : Opening f r t u) (l : u≤v) : Opening f r t v := by
  obtain ⟨i,j,x,y,b,a,z,d,w⟩ := h
  exact ⟨i,j,x,y,b,by omega,z,d,w⟩

theorem order (z : Train f.toState r t o u p w) : t≤u := by
  by_cases h : Bight.level r o=Bight.level r p
  · exact Nat.le_of_eq (Tack.unique z.ends.1 z.ends.2.1 h).1
  have h' := z.ends.2.2
  exact Nat.le_of_lt (Cairn.earlier z.ends.1 z.ends.2.1 (by omega))

theorem score (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    Opening f r t u ∨ 12*(Bight.level r p-Bight.level r o)≤(u:Int)-t ∨
    ∃ j q, Span f r j u q p ∧ u=j+20 ∧
      12*(Bight.level r q-Bight.level r o)≤(j:Int)-t := by
  induction z with
  | start => exact .inr (.inl (by omega))
  | @step j q u p k before y rise ih =>
    have l := before.ends.2.2
    have s : Span f r j u q p := ⟨⟨before.ends.2.1,by omega⟩,y,rise⟩
    rcases ih with h|h|⟨i,x,a,w,m⟩
    · exact .inl (h.more (by have c := s.eight;omega))
    · by_cases x : u<j+24
      · by_cases m : u=j+20
        · exact .inr (.inr ⟨j,q,s,m,h⟩)
        exact .inl ⟨j,u,q,p,order before,Nat.le_refl _,s,x,(Mast.frontier s x).2.2.mpr m⟩
      exact .inr (.inl (by omega))
    have pay := Mast.next a (by omega) s
    have d := a.rise
    exact .inr (.inl (by omega))

theorem train (z : Train f.toState r t o u p w)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    Opening f r t u ∨ 12*(Bight.level r p-Bight.level r o)≤(u:Int)-t+4 := by
  rcases score z b with a|h|⟨j,q,s,l,g⟩
  · exact .inl a
  · exact .inr (by omega)
  have y := s.rise
  exact .inr (by omega)

#print axioms Opening.more
#print axioms order
#print axioms score
#print axioms train
end LangtonsAnt.Pigment.Skeg
