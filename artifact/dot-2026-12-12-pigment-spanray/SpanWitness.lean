import SpanZone

/-!
# Delayed first contact at an extreme displacement

The two parity witnesses are visited at index horizon(R)−1. No
earlier visit is possible: in each block all phases on the relevant
ray have a single common position and a known minimum index.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Seal Fuse
set_option maxHeartbeats 0
variable {R k t : Nat} {p : Point} {i j : Fin 104}

def Leading (j : Fin 104) : Prop :=
  ∀ u : Fin 104, weight (point u)=weight (point j) → (point u).1%2=(point j).1%2 →
    point u=point j ∧ j.val≤u.val

def Markers : Prop :=
  point 31=(5,-2) ∧ point 7=(1,0) ∧ Leading 7 ∧
  point 46=(7,1) ∧ point 64=(6,2) ∧ Leading 64

structure Late (i : Fin 104) (R : Nat) (p : Point) : Prop where
  inside : Near (point i) R p
  far : 8≤p.1
  atEnd : (run (face i) (horizon R-1)).pos=p
  absent : ∀ t<horizon R-1, (run (face i) t).pos≠p

theorem Leading.before (a : Leading j) (h : (run (face i) t).pos=shift k (point j)) :
    104*k+j.val≤i.val+t := by
  obtain ⟨l,u,x,y⟩ := split_time i t
  have e := y.symm.trans h
  simp only [shift,Prod.mk.injEq] at e
  obtain ⟨pt,b⟩ := a u (by unfold weight;omega) (by omega)
  rw [pt] at e
  omega

theorem on_boundary (big : 7≤R) (a : Leading j) (far : 8≤(shift k (point j)).1)
    (inside : Near (point i) R (shift k (point j)))
    (time : 104*k+j.val+1=i.val+horizon R) : Late i R (shift k (point j)) := by
  have n := generous big
  refine ⟨inside,far,?_,?_⟩
  · rw [face,←run_add,show i.val+(horizon R-1)=104*k+j.val by omega,at_time]
  intro t l hit
  have z := a.before hit
  omega

theorem even_late (big : 7≤R) (m : Markers) (e : R%2=0) :
    Late 31 R (shift (R/2+1) (point 7)) := by
  obtain ⟨b,q,u,_⟩ := m
  apply on_boundary big u
  · rw [q];simp only [shift];omega
  · rw [b,q];simp only [Near,shift];omega
  change 104*(R/2+1)+7+1=31+horizon R
  unfold horizon
  rw [ite_eq_left e];omega

theorem odd_late (big : 7≤R) (m : Markers) (e : R%2≠0) :
    Late 46 R (shift (R/2+1) (point 64)) := by
  obtain ⟨_,_,_,b,q,u⟩ := m
  apply on_boundary big u
  · rw [q];simp only [shift];omega
  · rw [b,q];simp only [Near,shift];omega
  change 104*(R/2+1)+64+1=46+horizon R
  unfold horizon
  rw [ite_eq_right e];omega

theorem last (big : 7≤R) (m : Markers) : ∃ i p, Late i R p := by
  by_cases e : R%2=0
  · exact ⟨_,_,even_late big m e⟩
  exact ⟨_,_,odd_late big m e⟩

#print axioms Leading.before
#print axioms on_boundary
#print axioms even_late
#print axioms odd_late
#print axioms last
end LangtonsAnt.Pigment.SpanRay
