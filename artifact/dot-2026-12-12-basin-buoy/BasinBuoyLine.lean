import BasinBuoyFirst

/-!
# End margins and maximality at the low rank

The occupied interval is [x,x+m). In addition to Jetty's
hypotheses, neither rank-r neighbor beyond the two ends may
occur, and the rank r−1 rim must continue one more column
in each direction. This is not inferred from a shorter chain.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Gulf Pier Jetty

structure Line (s : State) (q : Bool) (x r : Int) (m : Nat) : Prop where
  chain : Chain s q x r m
  west : ¬At s q (x-1) (r-(x-1))
  east : ¬At s q (x+m) (r-(x+m))
  low_west : ¬At s q (x-2) (r-(x-2)-1)
  low_east : ¬At s q (x+m) (r-(x+m)-1)

variable {s : State} {q : Bool} {x r t : Int} {m n : Nat}

theorem Line.rim (a : Line s q x r m) (l : x-2≤t) (h : t≤x+m) :
    ¬At s q t (r-t-1) := by
  by_cases e : t=x-2
  · rw [e];exact a.low_west
  by_cases e : t=x+m
  · rw [e];exact a.low_east
  exact a.chain.rim t (by omega) (by omega)

theorem Line.expose (a : Line s q x r m) (l : x≤t) (h : t≤x+m) :
    Exposed s q t (r-t) := by
  have := a.chain.start
  refine ⟨by omega,fun p hp => a.chain.blank _ (by omega),a.rim (by omega) h,?_,?_⟩
  · rw [show r-t=r-(t-1)-1 by omega];exact a.rim (by omega) (by omega)
  rw [show r-t+1=r-(t-2)-1 by omega];exact a.rim (by omega) (by omega)

theorem Line.tip (a : Line s q x r m) (l : x≤t) (h : t<x+m) :
    Tip s q t (r-t) := by
  refine ⟨a.expose l (by omega),?_,a.chain.low _ l h⟩
  rw [show r-t-1=r-(t+1) by omega]
  exact a.expose (by omega) (by omega)

theorem Line.left (a : Line s false x r m) (h : 1≤m) :
    Row s false (x+1) (r+2) 1 3 := by
  have e : EndFree s false x (r-x) := by
    simpa only [EndFree,Bool.false_eq_true,ite_false,show r-x+1=r-(x-1) by omega] using a.west
  exact Jetty.three ((a.tip (by omega) (by omega)).three e) (by omega)

theorem Line.right (a : Line s true x r m) (h : 1≤m) :
    Row s true (x+m) (r+2) 1 3 := by
  let t := x+m-1
  have he : t+1=x+m := by unfold t;omega
  have e : EndFree s true t (r-t) := by
    simp only [EndFree,ite_true,he,show r-t-1=r-(x+m) by omega]
    exact a.east
  rw [←he]
  exact Jetty.three ((a.tip (by omega) (by omega)).three e) (by omega)

theorem Line.single (a : Line s q x r 1) :
    Row s q (x+1) (r+2) 1 3 := by
  cases q
  · exact a.left (by decide)
  exact a.right (by decide)

end LangtonsAnt.Basin.Buoy
