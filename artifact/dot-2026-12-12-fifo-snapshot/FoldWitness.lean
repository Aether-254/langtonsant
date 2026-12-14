import FoldDetect

/-!
# Physically reading finite edges

Given only an initial snapshot, an entire chain of locally
successful finite patches predicts the timestamp and the complete
ordered list *through that timestamp* at its target cut. Even
the local patches need no last-entry test or survival promise.
A successful circuit upgrades these predictions to final arrivals.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {X Y d : Int} {l r : List Int} {t n B q P : Nat} {v : Point}

theorem Patch.ledger_end (h : Patch B n l r d q) :
    prior B l n ++ visits (seed B l) n (q+1)=Fold.heights (d,r) := by
  obtain ⟨hx,hd⟩ := seed_pose B r
  have hi (j : Nat) (hj : j<1) : 0≤(run (seed B r) j).pos.1 := by
    rw [show j=0 by omega,run_zero,hx];omega
  have hh := h.extend hi 0 (by decide)
  have he : prior B r 0 ++ [(seed B r).pos.2]=0::r := past_zero h.fuel _ _ _
  rw [Int.zero_add,visits_zero hd hx (by decide) hi,he] at hh
  exact hh

theorem Snapshot.patch (h : Snapshot s X Y l t) (hs : Settled B l)
    (p : Patch B n l r d q) : Snapshot s (X+n) (Y+d) r (t+q) := by
  have hb := h.before
  have ht := h.positive
  obtain ⟨hm,hr⟩ := h.restore hs (Int.natCast_nonneg n)
  have hh (i : Nat) (hi : i≤q) :
      Mirrors 0 (X,Y) (run (seed B l) i) (run (run s t) i) :=
    mirror_prefix hm (fun j hj => p.inside j (by omega))
  have hu := hh q (Nat.le_refl _)
  rw [←run_add] at hu
  have ha : (run s (t+q)).pos.1=X+n ∧ (run s (t+q)).dir=.east := by
    rw [hu.1,p.copy.1,hu.2.1,p.copy.2.1]
    simp only [addPoint,(seed_pose B r).1,(seed_pose B r).2]
    exact ⟨by omega,trivial⟩
  refine ⟨by omega,fun u hx => h.white u (by omega),by omega,?_,?_⟩
  · apply pose_crossing
    · rw [Nat.sub_add_cancel (show 1≤t+q by omega)]
      exact ha.2
    rw [Nat.sub_add_cancel (show 1≤t+q by omega)]
    exact ha.1
  · have hv : visits (run s t) (n+X) (q+1)=(visits (seed B l) n (q+1)).map (·+Y) := by
      apply visits_shift _ _ (X,Y)
      intro j hj
      exact ⟨(hh j (by omega)).1,(hh j (by omega)).2.1⟩
    have he := visits_entries s (X+n) (t+q)
    rw [stamp_off (by omega),List.nil_append,Int.add_comm X, Nat.add_assoc,
      visits_add,hr,hv,←List.map_append,p.ledger_end] at he
    rw [Int.add_comm X,←he,heights,heights,List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_def]
    omega

theorem Snapshot.project (h : Snapshot s X Y l t)
    (hg : ∀ j, j≤n → live B (climb B l j)=true) :
    Snapshot s (X+n) (Y+winding B l n) (climb B l n) (t+elapsed B l n) := by
  by_cases hn : n=0
  · subst n
    simpa only [Int.natCast_zero,Int.add_zero,winding,climb,elapsed,Nat.add_zero] using h
  have hs : Settled B l := (live_iff.mp (hg 0 (Nat.zero_le _))).1
  exact h.patch hs ((live_chain hg).patch (by omega))

theorem Snapshot.future (h : Snapshot s X Y l t) (ht : test v P l=true) (n : Nat) :
    Complete s (X+n) (Y+winding P l n) (climb P l n) (t+elapsed P l n) := by
  have hg (j : Nat) (_ : j≤n) : live P (climb P l j)=true :=
    test_horizon_live ht (by omega) j
  exact ((h.project hg).trigger (test_climb ht n).1).1

#print axioms Patch.ledger_end
#print axioms Snapshot.patch
#print axioms Snapshot.project
#print axioms Snapshot.future

end LangtonsAnt.FreshPieces.Fold
