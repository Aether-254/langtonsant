import FoldBudgetReturn

/-!
# Every return fits inside a single gap

The last east arrival clock is intrinsically defined, without any
initial color assumption. A right excursion that will later come
back cannot contain a last arrival at *any* column: at lower columns
the ant is already farther east, and for higher columns the return
would violate permanence. The endpoint headings also force two
steps of slack on each side of the excursion.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def Final (s : State) (X : Int) (t : Nat) : Prop :=
  0<t ∧ LastEastCrossing s X (t-1)

def Gaps (s : State) (X : Int) (B : Nat) : Prop :=
  ∀ i : Nat, ∃ t u, Final s (X+i) t ∧ Final s (X+i+1) u ∧ u-t≤B

variable {s : State} {X Z Y : Int} {a r t u i B : Nat} {l : List Int}

theorem Final.unique (h : Final s X t) (g : Final s X u) : t=u := by
  have := h.1
  have := g.1
  have := last_unique h.2 g.2
  omega

theorem Final.pose (h : Final s X t) :
    (run s t).pos.1=X ∧ (run s t).dir=.east := by
  obtain ⟨hp,hd⟩ := crossing_pose h.2.1
  rw [Nat.sub_add_cancel h.1] at hp hd
  exact ⟨congrArg Prod.fst hp,hd⟩

theorem Final.after (h : Final s X t) (hu : t≤u) : X≤(run s u).pos.1 :=
  h.2.2 u (by have := h.1;omega)

theorem Final.order (h : Final s X t) (g : Final s Z u) (hx : X<Z) : t<u := by
  have := h.pose.1
  exact Nat.lt_of_not_ge (fun hu => by have := g.after hu;omega)

theorem Complete.final (h : Complete s X Y l t) : Final s X t := ⟨h.positive,h.last⟩

theorem Final.complete (h : Final s X t) (hb : s.pos.1<X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) :
    Complete s X (observed s X t).1 (observed s X t).2 t :=
  (Snapshot.of_crossing hb hw h.1 h.2.1).of_last h.2

theorem Flight.omits (h : Flight s X a r) (g : Final s Z u) (ha : a<u) : r<u := by
  have hh := g.pose.1
  have hg := h.back
  by_cases hr : r<u
  · exact hr
  have := g.after (Nat.le_of_not_gt hr)
  by_cases he : u=r
  · subst u
    have hq := g.pose.2.symm.trans h.landing.2
    contradiction
  have := h.abroad u ha (by omega)
  omega

private theorem horizontal_gap (h : t<u)
    (ht : (run s t).dir.horizontal=true) (hu : (run s u).dir.horizontal=true) :
    t+2≤u := by
  by_cases he : u=t+1
  · rw [he,run_succ] at hu
    cases hd : (run s t).dir <;> cases hc : (run s t).board (run s t).pos <;>
      simp [step,hd,hc,turn,Direction.right,Direction.left,Direction.horizontal] at ht hu
  omega

theorem Gaps.enclosed (g : Gaps s X B) (h : Final s X t)
    (hf : Flight s (X+i) a r) (ha : t≤a) :
    ∃ j : Nat, j<i ∧ ∃ v w, Final s (X+j) v ∧ Final s (X+j+1) w ∧
      v+2≤a+1 ∧ r+2≤w ∧ w-v≤B := by
  obtain ⟨u,_,hg,_⟩ := g i
  have hr := hf.back
  have hp := hf.positive
  have hu : a<u := Nat.lt_of_not_ge (fun he => by
    have := hg.after (show u≤r by omega)
    omega)
  obtain ⟨j,hj,⟨w,hw,hh⟩,hmin⟩ :=
    least_witness (fun k : Nat => ∃ w, Final s (X+k) w ∧ a<w) i ⟨u,hg,hu⟩
  cases j with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero] at hw
    have := h.unique hw
    omega
  | succ j =>
    obtain ⟨v,u,hv,hu,hb⟩ := g j
    rw [Int.natCast_succ,←Int.add_assoc] at hw
    have he := hu.unique hw
    subst w
    have hv' : v≤a := Nat.le_of_not_gt (fun hl => hmin j (by omega) ⟨v,hv,hl⟩)
    have hr' := hf.omits hu hh
    refine ⟨j,by omega,v,u,hv,hu,?_,?_,hb⟩
    · apply horizontal_gap (by omega)
      · rw [hv.pose.2];rfl
      rw [(crossing_pose hf.enter).2];rfl
    apply horizontal_gap hr'
    · rw [hf.landing.2];rfl
    rw [hu.pose.2];rfl

theorem Gaps.slack (g : Gaps s X B) (h : Final s X t)
    (hf : Flight s (X+i) a r) (ha : t≤a) : r-(a+1)+4≤B := by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := g.enclosed h hf ha
  have := hf.positive
  omega

#print axioms Final.complete
#print axioms Flight.omits
#print axioms Gaps.enclosed
#print axioms Gaps.slack

end LangtonsAnt.FreshPieces.Fold
