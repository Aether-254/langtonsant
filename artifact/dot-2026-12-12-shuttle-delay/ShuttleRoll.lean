import ShuttleRail
import ShuttleBudget

/-! # An accounted vertical zipper: exact mass change and both height endpoints. -/
namespace LangtonsAnt.Shuttle

variable {v : Bool} {Y : Int} {lo hi : Ray} {r r' : Ink} {i j : Port} {s : State}

theorem Edge.riseArc (h : Edge v Y lo (r ▻ hi) true i s)
    (hv : Valid true i r true j r') :
    ∃ t, Arc v s t 2 Y (Y+1) (pairBill r i j) ∧ Edge v (Y+1) (r' ▻ lo) hi true j t := by
  have h₀ : Mark v s.board Y r := (h.above 0).at_height (by omega)
  obtain ⟨t,hw,h'⟩ := h.rise hv
  refine ⟨t,arc_pair (y:=Y) h.pos h.dir h₀ hv hw ?_,h'⟩
  simp <;> omega

theorem Edge.fallArc (h : Edge v Y (r ▻ lo) hi false i s)
    (hv : Valid false i r false j r') :
    ∃ t, Arc v s t 2 (Y-2) (Y-1) (pairBill r i j) ∧ Edge v (Y-1) lo (r' ▻ hi) false j t := by
  have h₀ : Mark v s.board (Y-1) r := (h.below 0).at_height (by omega)
  obtain ⟨t,hw,h'⟩ := h.fall hv
  refine ⟨t,arc_pair (y:=Y-1) h.pos h.dir h₀ hv hw ?_,h'⟩
  simp <;> omega

theorem Edge.turnDownArc (h : Edge v Y lo (r ▻ hi) true i s)
    (hv : Valid true i r false j r') :
    ∃ t, Arc v s t 2 (Y-1) Y (pairBill r i j) ∧ Edge v Y lo (r' ▻ hi) false j t := by
  have h₀ : Mark v s.board Y r := (h.above 0).at_height (by omega)
  obtain ⟨t,hw,h'⟩ := h.turnDown hv
  refine ⟨t,arc_pair (y:=Y) h.pos h.dir h₀ hv hw ?_,h'⟩
  simp <;> omega

theorem Edge.turnUpArc (h : Edge v Y (r ▻ lo) hi false i s)
    (hv : Valid false i r true j r') :
    ∃ t, Arc v s t 2 (Y-1) Y (pairBill r i j) ∧ Edge v Y (r' ▻ lo) hi true j t := by
  have h₀ : Mark v s.board (Y-1) r := (h.below 0).at_height (by omega)
  obtain ⟨t,hw,h'⟩ := h.turnUp hv
  refine ⟨t,arc_pair (y:=Y-1) h.pos h.dir h₀ hv hw ?_,h'⟩
  simp <;> omega

end LangtonsAnt.Shuttle

/-!
# The five-row tip paid for exactly

The first ten moves leave the total unchanged, with an intermediate
rise by four. The end folds two cells out of the balance. During
the whole extension the running balance lies in [−3,4].
-/
namespace LangtonsAnt.Shuttle

variable {Y : Int} {v : Bool} {lo hi : Ray} {s : State}

theorem tenArc (h0 : Edge v Y lo
    (mask 10 ▻ mask 6 ▻ hi) true 2 s) :
    ∃ t, Arc v s t 10 Y (Y+1) ⟨0,4,0⟩ ∧ Edge v (Y+1)
      (mask 18 ▻ lo) (mask 18 ▻ hi) true 3 t := by
  obtain ⟨s1,w1,h1⟩ := h0.riseArc (j:=3) (r':=mask 6) (by decide +kernel)
  obtain ⟨s2,w2,h2⟩ := h1.turnDownArc (j:=4) (r':=mask 30) (by decide +kernel)
  obtain ⟨s3,w3,h3⟩ := h2.turnUpArc (j:=3) (r':=mask 30) (by decide +kernel)
  obtain ⟨s4,w4,h4⟩ := h3.turnDownArc (j:=2) (r':=mask 18) (by decide +kernel)
  obtain ⟨s5,w5,h5⟩ := h4.turnUpArc (j:=3) (r':=mask 18) (by decide +kernel)
  have z2 := Arc.join w1 w2
  have z3 := Arc.join z2 w3
  have z4 := Arc.join z3 w4
  have z5 := Arc.join z4 w5
  exact ⟨s5,z5.trim (by omega) (by decide +kernel),h5.at_height (by omega)⟩

theorem crestArc (h5 : Edge v (Y+1) (mask 18 ▻ lo)
    (mask 18 ▻ mask 17 ▻ mask 9 ▻ mask 23 ▻ hi) true 3 s) :
    ∃ t, Arc v s t 8 (Y+1) (Y+4) ⟨-2,1,-2⟩ ∧ Edge v (Y+4)
      (mask 5 ▻ mask 9 ▻ mask 10 ▻ mask 18 ▻ lo) (mask 17 ▻ hi) false 1 t := by
  obtain ⟨s6,w6,h6⟩ := h5.riseArc (j:=4) (r':=mask 10) (by decide +kernel)
  obtain ⟨s7,w7,h7⟩ := h6.riseArc (j:=3) (r':=mask 9) (by decide +kernel)
  obtain ⟨s8,w8,h8⟩ := h7.riseArc (j:=2) (r':=mask 5) (by decide +kernel)
  obtain ⟨s9,w9,h9⟩ := h8.turnDownArc (j:=1) (r':=mask 17) (by decide +kernel)
  have z7 := Arc.join w6 w7
  have z8 := Arc.join z7 w8
  have z9 := Arc.join z8 w9
  exact ⟨s9,z9.trim (by omega) (by decide +kernel),h9.at_height (by omega)⟩

theorem unwindArc (h9 : Edge v (Y+4)
    (mask 5 ▻ mask 9 ▻ mask 10 ▻ mask 18 ▻ lo) hi false 1 s) :
    ∃ t, Arc v s t 8 (Y-1) (Y+3) ⟨-1,1,0⟩ ∧ Edge v Y lo
      (mask 20 ▻ mask 12 ▻ mask 10 ▻ mask 6 ▻ hi) false 1 t := by
  obtain ⟨s10,w10,h10⟩ := h9.fallArc (j:=0) (r':=mask 6) (by decide +kernel)
  obtain ⟨s11,w11,h11⟩ := h10.fallArc (j:=1) (r':=mask 10) (by decide +kernel)
  obtain ⟨s12,w12,h12⟩ := h11.fallArc (j:=2) (r':=mask 12) (by decide +kernel)
  obtain ⟨s13,w13,h13⟩ := h12.fallArc (j:=1) (r':=mask 20) (by decide +kernel)
  have z11 := Arc.join w10 w11
  have z12 := Arc.join z11 w12
  have z13 := Arc.join z12 w13
  exact ⟨s13,z13.trim (by omega) (by decide +kernel),h13.at_height (by omega)⟩

theorem tipArc (h0 : Edge v Y lo
    (mask 10 ▻ mask 6 ▻ mask 17 ▻ mask 9 ▻ mask 23 ▻ hi) true 2 s) :
    ∃ t, Arc v s t 26 (Y-1) (Y+4) ⟨-3,4,-2⟩ ∧ Edge v Y lo
      (mask 20 ▻ mask 12 ▻ mask 10 ▻ mask 6 ▻ mask 17 ▻ hi) false 1 t := by
  obtain ⟨s1,w1,h1⟩ := tenArc h0
  obtain ⟨s2,w2,h2⟩ := crestArc h1
  obtain ⟨s3,w3,h3⟩ := unwindArc h2
  have hw := Arc.join (Arc.join w1 w2) w3
  rw [show 10+8+8=26 by decide] at hw
  exact ⟨s3,hw.trim (by omega) (by decide +kernel),h3⟩

end LangtonsAnt.Shuttle

/-!
# Uniform corridor and balance on the finite shuttle

Each rail pair preserves the budget of the turn. A complete lap
uses both orientations; the loss of two cells at the upper end is
recovered at the lower one. At no intermediate update does the
balance leave [−6,4], regardless of the number of laps.
-/
namespace LangtonsAnt.Shuttle

variable {Y : Int} {v : Bool} {lo hi : Ray} {s : State} {n k : Nat}

theorem advanceArc (h : Edge v Y lo (rail k (live (n+1) hi)) true 2 s) :
    ∃ t, Arc v s t (26+8*k) (Y-1) (Y+2*k+4) ⟨-3,4,-2⟩ ∧ Edge v Y lo (rail (k+1) (live n hi)) false 1 t := by
  induction k generalizing Y lo s with
  | zero =>
    rw [show 26+8*0=26 by decide]
    rw [show Y+2*((0:Nat):Int)+4=Y+4 by omega]
    exact tipArc (hi:=reserve n hi) h
  | succ k ih =>
    rw [rail] at h
    obtain ⟨s1,w1,h1⟩ := h.riseArc (j:=1) (r':=mask 18) (by decide +kernel)
    obtain ⟨s2,w2,h2⟩ := h1.riseArc (j:=2) (r':=mask 10) (by decide +kernel)
    obtain ⟨s3,w3,h3⟩ := ih h2
    obtain ⟨s4,w4,h4⟩ := h3.fallArc (j:=2) (r':=mask 12) (by decide +kernel)
    obtain ⟨s5,w5,h5⟩ := h4.fallArc (j:=1) (r':=mask 20) (by decide +kernel)
    refine ⟨s5,?_,h5.at_height (by omega)⟩
    rw [show 26+8*(k+1) = 2+2+(26+8*k)+2+2 by omega]
    exact ((((w1.join w2).join w3).join w4).join w5).trim (by omega) (by decide +kernel)

theorem lapArc (h : Ready k (n+1) lo hi s) :
    ∃ t, Arc false s t (56+16*k) (-(2*(k:Int)+6)) (2*k+4) ⟨-6,4,0⟩ ∧ Ready (k+1) n lo hi t := by
  unfold Ready at h ⊢
  obtain ⟨s1,w1,h1⟩ := advanceArc h
  have hr := h1.reverse
  rw [invert_twice] at hr
  have hr' : Edge true 0 (invert (rail (k+1) (live (n+1) hi)))
      (mask 4 ▻ rail k (live (n+1) lo)) true 1 s1 := hr
  obtain ⟨s2,w2,h2⟩ := hr'.riseArc (j:=2) (r':=mask 2) (by decide +kernel)
  obtain ⟨s3,w3,h3⟩ := advanceArc h2
  obtain ⟨s4,w4,h4⟩ := h3.fallArc (j:=2) (r':=mask 4) (by decide +kernel)
  have he := (h4.at_height (Z:=0) (by decide)).reverse
  rw [invert_twice] at he
  refine ⟨s4,?_,he⟩
  rw [show 56+16*k = 26+8*k+2+(26+8*k)+2 by omega]
  exact (((w1.join w2.reverse).join w3.reverse).join w4.reverse).trim (by omega) (by decide +kernel)

theorem prefixArc (h : Ready 0 n lo hi s) (k m : Nat) (hc : k+m=n) :
    ∃ t, Arc false s t (epoch k) (-(2*(k:Int)+4)) (2*k+2) ⟨-6,4,0⟩ ∧ Ready k m lo hi t := by
  induction k generalizing m with
  | zero =>
    have he : m=n := by omega
    subst m
    refine ⟨s,Arc.still ?_ _ _ ?_ (by decide),h⟩
    · unfold Ready at h
      rw [Inside,h.pos]
      change (0:Int) ≤ 2 ∧ (2:Int) ≤ 4
      decide
    · unfold Ready at h
      rw [h.pos]
      decide
  | succ k ih =>
    obtain ⟨s',w',h'⟩ := ih (m+1) (by omega)
    obtain ⟨t,w'',h''⟩ := lapArc h'
    rw [epoch_succ]
    exact ⟨t,(w'.join w'').trim (by omega) (by decide +kernel),h''⟩

theorem traverseArc (h : Edge v Y lo (rail k hi) true 2 s) :
    ∃ t a, Arc v s t (4*k) Y (Y+2*k) ⟨-1,1,0⟩ ∧ Edge v (Y+2*k) a hi true 2 t := by
  induction k generalizing Y lo s with
  | zero =>
    rw [rail] at h
    refine ⟨s,lo,Arc.still ?_ _ _ ?_ (by decide),h.at_height (by omega)⟩
    · rw [Inside,h.pos]
      change (0:Int) ≤ 2 ∧ (2:Int) ≤ 4
      decide
    · rw [h.pos]
      change Y ≤ height v (height v Y) ∧ height v (height v Y) ≤ Y+2*((0:Nat):Int)
      rw [height_twice]
      omega
  | succ k ih =>
    rw [rail] at h
    obtain ⟨s1,w1,h1⟩ := h.riseArc (j:=1) (r':=mask 18) (by decide +kernel)
    obtain ⟨s2,w2,h2⟩ := h1.riseArc (j:=2) (r':=mask 10) (by decide +kernel)
    obtain ⟨t,a,w3,h3⟩ := ih h2
    rw [show 4*(k+1) = 2+2+4*k by omega]
    exact ⟨t,a,((w1.join w2).join w3).trim (by omega) (by decide +kernel),h3.at_height (by omega)⟩

theorem last_advanceArc (h : Ready k 0 lo hi s) :
    ∃ t a, Arc false s t (40+12*k) (-(2*(k:Int)+4)) (2*k+4) ⟨-6,4,-2⟩ ∧ Edge true (stopRow k) a (mask 17 ▻ lo) true 4 t := by
  unfold Ready at h
  obtain ⟨s1,w1,h1⟩ := advanceArc h
  have hr := h1.reverse
  rw [invert_twice] at hr
  have hr' : Edge true 0 (invert (rail (k+1) (live 0 hi)))
      (mask 4 ▻ rail k (live 0 lo)) true 1 s1 := hr
  obtain ⟨s2,w2,h2⟩ := hr'.riseArc (j:=2) (r':=mask 2) (by decide +kernel)
  obtain ⟨s3,a,w3,h3⟩ := traverseArc h2
  unfold live at h3
  obtain ⟨s4,w4,h4⟩ := tenArc h3
  obtain ⟨s5,w5,h5⟩ := h4.riseArc (j:=4) (r':=mask 10) (by decide +kernel)
  rw [show 40+12*k=26+8*k+2+4*k+10+2 by omega]
  exact ⟨s5,_,((((w1.join w2.reverse).join w3.reverse).join w4.reverse).join w5.reverse).trim
    (by omega) (by decide +kernel),
    h5.at_height (by unfold stopRow;omega)⟩

theorem exitArc (h : Ready 0 n lo hi s) :
    ∃ t a, Arc false s t (splitTime n) (-(2*(n:Int)+4)) (2*n+4) ⟨-6,4,-2⟩ ∧ Edge true (stopRow n) a (mask 17 ▻ lo) true 4 t := by
  obtain ⟨s1,w1,h1⟩ := prefixArc h n 0 (by omega)
  obtain ⟨s2,a,w2,h2⟩ := last_advanceArc h1
  exact ⟨s2,a,(w1.join w2).trim (by omega) (by decide +kernel),h2⟩

end LangtonsAnt.Shuttle
