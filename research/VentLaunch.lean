import VentRetry

/-! An ordinary east launch can only cross the uncovered roof on
its first step. In that case we know both flips and get a seal. -/
namespace LangtonsAnt.Twelve.Energy.Vent
open Sill
open WidthTen (Outcome)

variable {s : State} {D X B : Int} {t u k a : Nat} {r : Item}

theorem Zone.flight (g : Zone s D X B r t)
    (hx : (run s t).pos.1=X+1) (hu : weight (run s t).pos ≤ B+12)
    (hd : (run s t).dir=.east) (hz : Tape (X+1) B (run s t).board r.z)
    (hl : lob r (weight (run s t).pos-B) ≠ true) (hf : Brink.Flight s X B t u) :
    weight (run s u).pos ≤ B+12 := by
  have ht := hf.1
  by_cases h : t=u
  · subst u;exact hu
  cases u with
  | zero => omega
  | succ u =>
    obtain ⟨xu,yu⟩ := hf.2 u (by omega) (by omega)
    have hm : (run s (u+1)).pos=move (run s u).pos (run s (u+1)).dir := rfl
    by_cases hv : B+12 < weight (run s (u+1)).pos
    · have hh := g.high ht
      have hloc : phase r=0 ∧ (run s u).pos.1=X+1 ∧ weight (run s u).pos=B+12 ∧
          (run s (u+1)).dir=.north := by
        rw [hm] at hv hh
        unfold roof at hh
        cases he : (run s (u+1)).dir <;> rw [he] at hv hh <;>
          simp [move,weight] at hv hh yu ⊢ <;> split at hh <;> omega
      obtain ⟨hp,xx,yy,hn⟩ := hloc
      by_cases htu : t=u
      · subst u
        change turn ((run s t).board (run s t).pos) (run s t).dir=.north at hn
        have hb := hz (run s t).pos (by omega) (by omega) (by omega)
        rw [hx,yy] at hb
        simp only [Int.sub_self,Int.toNat_zero,Nat.mul_zero,Nat.zero_add,
          show B+12-B=12 by omega] at hb
        rw [hb,hd] at hn
        change turn (r.z.testBit 12) .east=.north at hn
        have hb' : r.z.testBit 12 = true := by cases h : r.z.testBit 12 <;> rw [h] at hn <;>
          first | contradiction | rfl
        exact (hl (by simp [lob,hp,yy,hb',show B+12-B=12 by omega])).elim
      cases u with
      | zero => omega
      | succ v =>
        obtain ⟨xv,yv⟩ := hf.2 v (by omega) (by omega)
        have hvp := g.rim.axis.trans (axisParity_run s (v+1)).symm
        unfold axisParity at hvp
        rw [yy] at hvp
        have hm' : (run s (v+1)).pos=move (run s v).pos (run s (v+1)).dir := rfl
        rw [hm'] at xx yy
        cases d : (run s (v+1)).dir <;> rw [d] at xx yy hvp <;>
          simp only [move,weight,Direction.horizontal,Bool.false_eq_true,↓reduceIte] at xx yy yv hvp <;>
          omega
    omega

theorem Zone.excludes (g : Zone s D X B r t)
    (hx : (run s t).pos.1=X+1) (hu : weight (run s t).pos ≤ B+12)
    (hd : (run s t).dir=.east) (hz : Tape (X+1) B (run s t).board r.z)
    (hl : lob r (weight (run s t).pos-B) ≠ true) :
    Brink.ExcludesDuring false s X B (reach r) t := by
  intro u x h hf xp yp _ past hs
  have := g.flight hx hu hd hz hl hf
  simp only [inBand,Bool.and_eq_true,decide_eq_true_eq]
  by_cases he : x < reach r
  · have := g.align
    have := g.range
    have := g.rim.low u (by omega) (by omega) past
    omega
  simp only [Brink.stop,he,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at hs
  split at hs <;> first | contradiction | omega

def Trace (s : State) (D X B : Int) (a t : Nat) (special : Bool) : Outcome → Prop
  | .timeout => True
  | .wall => False
  | .seed => ∃ j, Subband.Embedded 13 B (run s j)
  | .west z y => ∃ j, t ≤ j ∧ Frame s X B j ∧ (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B=y ∧ ColMask X B (run s j).board a ∧ Tape (X+1) B (run s j).board z ∧
      (special = true → Sealed s D B j)

theorem Zone.lob (g : Zone s D X B r t) (f : Frame s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (h : lob r (weight (run s t).pos-B) = true) :
    Trace s D X B a t true (.west (r.z ^^^ 2^12) 12) := by
  simp only [Vent.lob,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,hy⟩,hb⟩ := h
  have he : X=D := by have := g.align; simp [reach,hp] at this;omega
  have hi : 13*((run s t).pos.1-(X+1)).toNat+(weight (run s t).pos-B).toNat=12 := by omega
  have hc := hz _ (Int.le_of_eq hx.symm) (by omega) (by omega)
  rw [hi,hb] at hc
  have hn : (run s (t+1)).dir=.north := by
    change turn ((run s t).board (run s t).pos) (run s t).dir = _
    rw [hc,hd];rfl
  have hm : (run s (t+1)).pos=move (run s t).pos .north := by rw [←hn];rfl
  have hx₁ : (run s (t+1)).pos.1=D+1 := by rw [hm];simp [move,hx,he]
  have hy₁ : weight (run s (t+1)).pos=B+13 := by
    rw [hm];simp only [move,weight] at hy ⊢;omega
  have hseal := g.rim.seal hx₁ hy₁ hn
  have hblack := g.rim.up hx₁ hy₁ hn
  have hw : (run s (t+2)).dir=.west := by
    change turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = _
    rw [hblack,hn];rfl
  have hm₂ : (run s (t+2)).pos=move (run s (t+1)).pos .west := by rw [←hw];rfl
  have hx₂ : (run s (t+2)).pos.1=X := by rw [hm₂];simp only [move];omega
  have hy₂ : weight (run s (t+2)).pos-B=12 := by
    rw [hm₂];simp only [move,weight] at hy₁ ⊢;omega
  have f₁ := g.step_to f (by omega)
  have f₂ : Frame s X B (t+2) := (g.later (Nat.le_succ _)).step_to f₁ (by
    change (run s (t+2)).pos.1 ≤ D+1;omega)
  refine ⟨t+2,by omega,f₂,hx₂,hw,hy₂,?_,?_,fun _ => hseal.later (by omega)⟩
  · intro p xp yl yu
    change flip (flip (run s t).board (run s t).pos) (run s (t+1)).pos p = _
    rw [flip_other _ (by intro e;subst p;omega),flip_other _ (by intro e;subst p;omega)]
    exact ha _ xp yl yu
  · have hz' := hz.flip_at (Int.le_of_eq hx.symm) (by omega) (by omega)
    rw [hi] at hz'
    intro p xp yl yu
    change flip (run s (t+1)).board (run s (t+1)).pos p = _
    rw [flip_other _ (by intro e;subst p;omega)]
    exact hz' _ xp yl yu

theorem Zone.launch (g : Zone s D X B r t) (f : Frame s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hu : weight (run s t).pos ≤ B+12) (k : Nat) :
    Trace s D X B a t (Vent.lob r (weight (run s t).pos-B))
      (launch k r (weight (run s t).pos-B)) := by
  rw [Vent.launch]
  by_cases h : Vent.lob r (weight (run s t).pos-B) = true
  · rw [ite_eq_left h,h];exact g.lob f hx hd ha hz h
  rw [ite_eq_right h]
  have hp := (f.guard t (by omega) (by omega)).1
  have hr : Brink.TraceAt (X-5) (X+9) s X B a t
      (Brink.launch false (reach r) k r.z (weight (run s t).pos-B)) := by
    unfold Brink.launch
    apply Brink.roll_during (by omega) (g.excludes hx hu hd hz h)
      ⟨Nat.le_refl _,fun _ _ _ => by omega⟩ (fun i hi => f.guard i (by omega))
    exact ⟨ha,hz,by omega,by omega,hd,by decide⟩
  cases ho : Brink.launch false (reach r) k r.z (weight (run s t).pos-B) <;> rw [ho] at hr
  case west =>
    obtain ⟨j,hj,guard,hx',hd',hy',hc',hz'⟩ := hr
    exact ⟨j,hj,⟨f.west,f.fresh,f.axis,guard⟩,hx',hd',hy',hc',hz',fun he => (h he).elim⟩
  all_goals exact hr

#print axioms Zone.launch
end LangtonsAnt.Twelve.Energy.Vent
