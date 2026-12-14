import FoldProductive

/-!
# Physical schedules from an arbitrary productive start

The artificial seed has a blank half-plane already at depth D.
Thus its transients and eventual translation can be witnessed on the
seed itself, not just via an independent realization. On any actual
snapshot all projected arrivals are permanent, even before closing
the first loop.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {b : Board} {X Y y : Int} {B n i t : Nat} {l : List Int}

theorem Ready.white (h : Ready B (launch b y) l) {p : Point}
    (hp : (depth B:Int)≤p.1) :
    (rebuild B (launch b y) l).board p=b p := by
  induction l generalizing b y with
  | nil => rfl
  | cons z l ih =>
    rw [Ready] at h
    obtain ⟨hw,hr⟩ := h
    rw [rebuild,ih hr,(duration_valid B (launch b y)).2.1]
    have hh (j : Nat) (_ : 0≤j) (hj : j<duration B (launch b y)) :
        (run (launch b y) j).pos.1<(depth B:Int) := by
      have := peak_cost rfl rfl hw hj
      unfold depth
      omega
    exact eastern_board_fixed (Nat.zero_le _) hh hp

theorem Settled.white (h : Settled B l) {p : Point} (hp : (depth B:Int)≤p.1) :
    (seed B l).board p=false := Ready.white h hp

theorem Prefix.snapshot (h : Prefix B l n) (hn : depth B≤n) :
    Snapshot (seed B l) n (winding B l n) (climb B l n) (elapsed B l n) := by
  have hs := (live_iff.mp h.head).1
  have hb := live_minimum h.head
  have hp : 0<n := by unfold depth at hn;omega
  have hh := (live_chain h).patch hp
  refine ⟨by rw [(seed_pose B l).1];omega,fun p hz => hs.white (by omega),
    hh.duration,?_,hh.heights hs hn hp⟩
  apply pose_crossing
  · rw [Nat.sub_add_cancel hh.duration];exact h.entry.2
  rw [Nat.sub_add_cancel hh.duration];exact h.entry.1

theorem Snapshot.progress (h : Snapshot s X Y l t) (hp : Productive B l) (n : Nat) :
    Complete s (X+n) (Y+winding B l n) (climb B l n) (t+elapsed B l n) :=
  (h.project (hp.prefix n)).complete (hp.residual n).ready (hp.residual n).survives

theorem Productive.complete (h : Productive B l) (hn : depth B≤n) :
    Complete (seed B l) n (winding B l n) (climb B l n) (elapsed B l n) :=
  ((h.prefix n).snapshot hn).complete (h.residual n).ready (h.residual n).survives

theorem Productive.generator (h : Productive B l) :
    ∃ (i : Nat) (v : Point) (P : Nat), depth B≤i ∧ i<deadline B ∧ v.1.toNat≤capacity B ∧ P≤B*capacity B ∧
      test v P (climb B l i)=true ∧ NoShorter (seed P (climb B l i)) P ∧
      horizon v P (climb B l i)≤B := by
  obtain ⟨i,p,w,Q,hd,hp,hi,hg⟩ := h.cycle
  rw [Code.find_eq] at hg
  have ht := circuit_sound hg
  have hn : p=w.1.toNat := by
    have he := congrArg Prod.fst (circuit_iff.mp hg).2.2.2.1
    simp only at he
    omega
  rw [hn] at hg
  have hb := (test_cutoff ht).mp hg
  obtain ⟨v,P,hu,hm,_⟩ := primitive_generator ht
  have hh : horizon v P (climb B l i)≤B := by rwa [same_test_horizon hu ht]
  exact ⟨i,v,P,hd,by omega,primitive_capacity hu hm hh,primitive_period hu hm hh,hu,hm,hh⟩

theorem Complete.primitive {P : Nat} {v : Point} (h : Complete s X Y l t)
    (ht : test v P l=true) (hm : NoShorter (seed P l) P) :
    HighwayFrom s t P v ∧ NoShorter s P := by
  have hr := h.snapshot.reference (test_settled ht (by omega)) (test_survives ht)
  exact ⟨h.test_highway ht,hr.noShorter_iff.mpr hm⟩

theorem Snapshot.breakout (h : Snapshot s X Y l t) (hp : Productive B l) :
    ∃ (i : Nat) (v : Point) (P : Nat), i<deadline B ∧ 0<v.1 ∧ 0<P ∧ v.1.toNat≤capacity B ∧ P≤B*capacity B ∧
      HighwayFrom s (t+elapsed B l i) P v ∧ NoShorter s P := by
  obtain ⟨i,v,P,_,hi,hv,hq,ht,hm,_⟩ := hp.generator
  obtain ⟨hx,ht'⟩ := test_positive ht
  exact ⟨i,v,P,hi,hx,ht',hv,hq,(h.progress hp i).primitive ht hm⟩

theorem Productive.breakout (h : Productive B l) :
    ∃ (i : Nat) (v : Point) (P : Nat), i<deadline B ∧ 0<v.1 ∧ 0<P ∧ v.1.toNat≤capacity B ∧ P≤B*capacity B ∧
      HighwayFrom (seed B l) (elapsed B l i) P v ∧ NoShorter (seed B l) P := by
  obtain ⟨i,v,P,hd,hi,hv,hq,ht,hm,_⟩ := h.generator
  obtain ⟨hx,ht'⟩ := test_positive ht
  exact ⟨i,v,P,hi,hx,ht',hv,hq,(h.complete hd).primitive ht hm⟩

#print axioms Settled.white
#print axioms Prefix.snapshot
#print axioms Snapshot.progress
#print axioms Productive.complete
#print axioms Productive.generator
#print axioms Snapshot.breakout
#print axioms Productive.breakout

end LangtonsAnt.FreshPieces.Fold
