import FoldCalibrate

/-!
# Exact physical meaning of productivity

On a completed cut the productive horizon is exactly a uniform
bound on (1) all subsequent source preparations and (2) all
successive last-arrival gaps. Absolute arrival times are not
bounded. The characterization also applies to a mere snapshot
when one additionally asks whether that arrival is permanent.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Bounded (s : State) (X : Int) (B : Nat) : Prop :=
  ∀ i : Nat, ∃ Y l t W r u,
    Complete s (X+i) Y l t ∧ Complete s (X+i+1) W r u ∧
      Settled B l ∧ u-t≤B

variable {s : State} {X Y : Int} {l : List Int} {B F t : Nat}

theorem Snapshot.bounded (h : Snapshot s X Y l t) (hp : Productive B l) :
    Bounded s X B := by
  intro i
  have g := h.progress hp (i+1)
  rw [Int.natCast_succ,←Int.add_assoc,elapsed] at g
  have hh := (delay_window (live_iff.mp (hp i)).2.2).1
  exact ⟨_,_,_,_,_,_,h.progress hp i,g,(hp.residual i).ready,by omega⟩

theorem Bounded.track (h : Bounded s X B) (g : Complete s X Y l t) (i : Nat) :
    Complete s (X+i) (Y+winding B l i) (climb B l i) (t+elapsed B l i) ∧
      live B (climb B l i)=true := by
  have law (j : Nat) {u : Nat} {Z : Int} {r : List Int}
      (hc : Complete s (X+j) Z r u) :
      live B r=true ∧
        Complete s (X+j+1) (Z+rise B r) (advance B r) (u+delay B r) := by
    obtain ⟨_,_,_,W,a,w,ha,hg,hs,hb⟩ := h j
    obtain ⟨rfl,rfl,rfl⟩ := hc.unique ha
    obtain ⟨hv,hd,hy,hr⟩ := hc.calibrate hg hs hb
    have := hc.order hg (by omega)
    rw [hy,hr,hd,show Z+(W-Z)=W by omega,show u+(w-u)=w by omega]
    exact ⟨hv,hg⟩
  have hc : Complete s (X+i) (Y+winding B l i) (climb B l i) (t+elapsed B l i) := by
    induction i with
    | zero =>
      simpa only [Int.natCast_zero,Int.add_zero,winding,climb,elapsed,Nat.add_zero] using g
    | succ i ih =>
      rw [Int.natCast_succ,←Int.add_assoc,winding,←Int.add_assoc,climb,elapsed,←Nat.add_assoc]
      exact (law i ih).2
  exact ⟨hc,(law i hc).1⟩

theorem Complete.productive_iff (h : Complete s X Y l t) :
    Productive B l ↔ Bounded s X B :=
  ⟨h.snapshot.bounded,fun hb i => (hb.track h i).2⟩

theorem Snapshot.productive_iff (h : Snapshot s X Y l t) :
    Productive B l ↔ LastEastCrossing s X (t-1) ∧ Bounded s X B := by
  refine ⟨fun hp => ⟨(h.last_iff hp.ready).mpr hp.survives,h.bounded hp⟩,?_⟩
  rintro ⟨hl,hb⟩
  exact (h.of_last hl).productive_iff.mpr hb

theorem Bounded.mono (h : Bounded s X B) (hb : B≤F) : Bounded s X F := by
  intro i
  obtain ⟨_,_,_,_,_,_,hc,hg,hs,hu⟩ := h i
  exact ⟨_,_,_,_,_,_,hc,hg,(hs.stable hb).1,by omega⟩

theorem Bounded.first (h : Bounded s X B) :
    ∃ Y l t, Complete s X Y l t ∧ Productive B l := by
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := h 0
  rw [Int.natCast_zero,Int.add_zero] at hc
  exact ⟨_,_,_,hc,hc.productive_iff.mpr h⟩

theorem Bounded.breakout (h : Bounded s X B) :
    ∃ (T : Nat) (v : Point) (P : Nat), 0<v.1 ∧ 0<P ∧ v.1.toNat≤capacity B ∧
      P≤B*capacity B ∧ HighwayFrom s T P v ∧ NoShorter s P := by
  obtain ⟨_,_,_,hc,hp⟩ := h.first
  obtain ⟨_,_,_,_,hx,ht,hv,hq,hh,hm⟩ := hc.snapshot.breakout hp
  exact ⟨_,_,_,hx,ht,hv,hq,hh,hm⟩

#print axioms Snapshot.bounded
#print axioms Bounded.track
#print axioms Complete.productive_iff
#print axioms Snapshot.productive_iff
#print axioms Bounded.first
#print axioms Bounded.breakout

end LangtonsAnt.FreshPieces.Fold
