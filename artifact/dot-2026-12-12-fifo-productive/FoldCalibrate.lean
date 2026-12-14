import FoldBreakout

/-!
# Calibrating the next physical edge with local time only

The absolute trajectory time may greatly exceed B. The hypotheses
charge only the preparation of the source list and the difference
between two adjacent permanent arrival times.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {X Y W : Int} {l r : List Int} {t u B : Nat}

theorem Complete.local_last (h : Complete s X Y l t) (g : Complete s (X+1) W r u)
    (hs : Settled B l) :
    LastEastCrossing (seed B l) 1 (u-t-1) := by
  have hh := h.snapshot.reference hs (h.survives hs)
  have ht := h.order g (by omega)
  have hx (i : Nat) : (run s (t+i)).pos.1=(run (seed B l) i).pos.1+X :=
    congrArg Prod.fst (hh i).1.1
  have he : t+(u-t-1)=u-1 := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hw := g.last.1.1
    unfold East at hw ⊢
    have := hx (u-t-1)
    rw [he] at this
    omega
  · have hw := g.last.1.2
    unfold East at hw ⊢
    have := hx (u-t-1+1)
    rw [show t+(u-t-1+1)=u-1+1 by omega] at this
    omega
  intro j hj
  have := hx j
  have := g.after (show u≤t+j by omega)
  unfold East
  omega

theorem Complete.calibrate (h : Complete s X Y l t) (g : Complete s (X+1) W r u)
    (hs : Settled B l) (hb : u-t≤B) :
    live B l=true ∧ delay B l=u-t ∧ rise B l=W-Y ∧ advance B l=r := by
  have ht := h.order g (by omega)
  have he := h.local_last g hs
  have hd : delay B l=u-t := by rw [delay_eq (by omega) he];omega
  obtain ⟨hx,hp⟩ := hs.unique (h.prepare (show t≤u by omega)).1
  have hu := h.delay_law g (Nat.le_refl _)
  have ha := (delay_window (show 0<delay B l by omega)).2.2.1
  have hc := (delay_window (show 0<delay u l by omega)).2.2.1
  rw [hd,census,hx,hp] at ha
  rw [hu,census] at hc
  have ho : output B l=output u l := ha.symm.trans hc
  refine ⟨live_iff.mpr ⟨hs,fun i _ => h.survives hs i,by omega⟩,hd,?_⟩
  have hh := h.labels g (Nat.le_refl _)
  simp only [advance,rise,ho] at hh ⊢
  exact hh

theorem Productive.mono {F : Nat} (h : Productive B l) (hb : B≤F) : Productive F l := by
  have hv (i : Nat) : live F (climb B l i)=true ∧
      advance F (climb B l i)=climb B l (i+1) := by
    have hp := h.residual i
    have hg := prospect_patch (live_prospect (h i)
      (settled_iff.mpr (h.residual (i+1)).ready))
    obtain ⟨hk,he,_,_⟩ := delay_window (live_iff.mp (h i)).2.2
    have hd := (live_iff.mp (h i)).2.2
    have hl : LastEastCrossing (seed B (climb B l i)) 1 (delay B (climb B l i)-1) := by
      refine ⟨?_,fun j hj => hg.after (h.residual (i+1)).survives (by omega)⟩
      apply pose_crossing
      · rw [Nat.sub_add_cancel hd];exact he.2
      rw [Nat.sub_add_cancel hd];exact he.1
    obtain ⟨hs,hx,hp'⟩ := hp.ready.stable hb
    rw [←hx] at hl
    have hy := delay_eq (P:=F) (by omega) hl
    rw [Nat.sub_add_cancel hd] at hy
    have ha := (delay_window (show 0<delay F (climb B l i) by omega)).2.2.1
    rw [hy,census,hx,hp'] at ha
    have hc := (delay_window hd).2.2.1
    have ho := ha.symm.trans hc
    refine ⟨live_iff.mpr ⟨hs,?_,by omega⟩,?_⟩
    · intro j _
      rw [hx];exact hp.survives j
    simp only [advance,rise,ho,climb]
  have ha (i : Nat) : climb F l i=climb B l i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [climb,ih];exact (hv i).2
  intro i
  rw [ha]
  exact (hv i).1

#print axioms Complete.local_last
#print axioms Complete.calibrate
#print axioms Productive.mono

end LangtonsAnt.FreshPieces.Fold
