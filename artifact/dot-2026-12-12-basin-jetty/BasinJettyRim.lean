import BasinJettyPay

/-!
# Consecutive contacts at one exposed rank

The occupied columns are [x,x+m); directly below them the empty
rank is required as far west as x−1. No temporal ordering of
the low contacts is assumed. Both signed orientations are covered.
-/
namespace LangtonsAnt.Basin.Jetty
open Grid Gulf Pier Cone Cape

structure Chain (s : State) (q : Bool) (x r : Int) (m : Nat) : Prop where
  start : s.pos.1<x-1
  blank : Clear s (x-1)
  rim : ∀ t, x-1≤t → t<x+m → ¬At s q t (r-t-1)
  low : ∀ t, x≤t → t<x+m → At s q t (r-t)

variable {s : State} {q : Bool} {x r t : Int} {m : Nat}

theorem Chain.exposed (a : Chain s q x r m) (l : x<t) (u : t<x+m) :
    Exposed s q t (r-t) := by
  have := a.start
  refine ⟨by omega,fun p h => a.blank p (by omega),a.rim t (by omega) u,?_,?_⟩
  · rw [show r-t=r-(t-1)-1 by omega]
    exact a.rim _ (by omega) (by omega)
  rw [show r-t+1=r-(t-2)-1 by omega]
  exact a.rim _ (by omega) (by omega)

theorem Chain.ends (a : Chain s q x r m) (l : x≤t) (u : t<x+m) :
    At s q t (r-t+1) ∧ At s q (t+1) (r-t) := by
  have hs : s.pos.1<t := by have := a.start;omega
  have hc : Clear s t := fun p h => a.blank _ (by omega)
  have low := a.low t l u
  have hl := a.rim t (by omega) u
  have hw : ¬At s q (t-1) (r-t) := by
    rw [show r-t=r-(t-1)-1 by omega]
    exact a.rim _ (by omega) (by omega)
  have hm := marked low hs hc (.inl ⟨hl,hw⟩)
  obtain ⟨i,hi⟩ := low
  obtain ⟨p,w⟩ := legs (Touch.pos hi hs) hi hm hl hw
  exact ⟨⟨_,w⟩,⟨_,p⟩⟩

theorem Chain.pair (a : Chain s q x r m) (l : x<t) (u : t<x+m) :
    Thrice s q t (r-t+1) ∧ Twice s q t (r-t+2) ∧ Twice s q (t+1) (r-t+1) := by
  apply (a.exposed l u).two (a.low _ (by omega) u)
  rw [show r-t+1=r-(t-1) by omega]
  exact a.low _ (by omega) (by omega)

theorem Chain.three (a : Chain s q x r m) (l : x+2≤t) (u : t<x+m) :
    Thrice s q t (r-t+2) := by
  apply triple (a.exposed (by omega) u) _ (a.low _ (by omega) u)
  · rw [show r-t+1=r-(t-1) by omega]
    exact a.low _ (by omega) (by omega)
  · rw [show r-t+2=r-(t-2) by omega]
    exact a.low _ (by omega) (by omega)
  rw [show r-t+1=r-(t-1) by omega]
  exact a.exposed (by omega) (by omega)

end LangtonsAnt.Basin.Jetty
