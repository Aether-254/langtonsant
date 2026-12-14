import FoldObserve

/-!
# Exact finite detection of eastward translating tails

Given an initially untouched right half-plane, the detector uses
only history through the requested time and the bit-mask list test.
Every hit is a translation from that very time. Conversely, every
eastward translation on a finite-support board produces a hit on
*every* sufficiently far cut, at its genuine final arrival.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay DiagonalStrip

def detects (s : State) (X : Int) (v : Point) (P t : Nat) : Bool :=
  let a := sweep X t s []
  decide (0<t ∧ a.1.dir=.east ∧ a.1.pos.1=X) &&
    Code.check v P (markOf a.2.reverse).2

variable {s : State} {X Y : Int} {v : Point} {P T t u Q : Nat} {l : List Int}

theorem detects_iff :
    detects s X v P t=true ↔
      0<t ∧ Crossing X s (t-1) ∧ test v P (observed s X t).2=true := by
  simp only [detects,observed,sweep_eq,Code.check_eq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ht,hd,hx⟩,hh⟩
    refine ⟨ht,pose_crossing ?_ ?_,hh⟩
    · rwa [Nat.sub_add_cancel ht]
    rwa [Nat.sub_add_cancel ht]
  rintro ⟨ht,hc,hh⟩
  obtain ⟨hp,hd⟩ := crossing_pose hc
  rw [Nat.sub_add_cancel ht] at hp hd
  exact ⟨⟨ht,hd,congrArg Prod.fst hp⟩,hh⟩

theorem Snapshot.detects (h : Snapshot s X Y l t) (ht : test v P l=true) :
    Fold.detects s X v P t=true := by
  apply detects_iff.mpr
  rw [h.observed]
  exact ⟨h.positive,h.enter,ht⟩

theorem detects_sound (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (h : detects s X v P t=true) :
    Complete s X (observed s X t).1 (observed s X t).2 t ∧ HighwayFrom s t P v := by
  obtain ⟨ht,hc,hh⟩ := detects_iff.mp h
  exact (Snapshot.of_crossing hb hw ht hc).trigger hh

theorem detects_unique {w : Point}
    (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (h : detects s X v P t=true) (g : detects s X w Q u=true) : t=u :=
  ((detects_sound hb hw h).1.unique (detects_sound hb hw g).1).2.2

theorem Panel.detects_iff (h : Panel s T P v X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) :
    detects s X v P t=true ↔ 0<t ∧ LastEastCrossing s X (t-1) := by
  have hb : s.pos.1<X := h.far 0 (Nat.zero_le _)
  constructor
  · intro he
    have hc := (detects_sound hb hw he).1
    exact ⟨hc.positive,hc.last⟩
  rintro ⟨ht,hl⟩
  have hs := Snapshot.of_crossing hb hw ht hl.1
  exact hs.detects (h.emits_test hw (hs.of_last hl).emits)

theorem detects_eventually (h : HighwayFrom s T P v)
    (hf : FiniteSupport s.board) (hm : 0<v.1) :
    ∃ R : Int, ∀ X : Int, R≤X → s.pos.1<X ∧ (∀ p : Point, X≤p.1 → s.board p=false) ∧
      ∃ t : Nat, T+P<t ∧ detects s X v P t=true ∧
        ∀ u, detects s X v P u=true → u=t := by
  obtain ⟨R,hp,hr⟩ := far_panel h hf hm
  refine ⟨R,?_⟩
  intro X hx
  have hu : Panel s T P v X :=
    ⟨h,hm,hp.period,fun i hi => Int.lt_of_lt_of_le (hp.far i hi) hx⟩
  have hb : s.pos.1<X := hu.far 0 (Nat.zero_le _)
  have hw (p : Point) (hh : X≤p.1) : s.board p=false := hr p (Int.le_trans hx hh)
  obtain ⟨e,he⟩ := hu.last
  have hg : detects s X v P (e+1)=true := (hu.detects_iff hw).mpr ⟨by omega,he⟩
  refine ⟨hb,hw,e+1,?_,hg,fun _ h' => detects_unique hb hw h' hg⟩
  exact Nat.lt_of_not_ge (fun hz => Int.not_le_of_gt (hu.far _ hz) he.1.2)

theorem detects_tail_iff (hf : FiniteSupport s.board) :
    (0<v.1 ∧ ∃ T, HighwayFrom s T P v) ↔
      ∃ X t, s.pos.1<X ∧ (∀ p : Point, X≤p.1 → s.board p=false) ∧
        detects s X v P t=true := by
  constructor
  · rintro ⟨hm,T,h⟩
    obtain ⟨R,hr⟩ := detects_eventually h hf hm
    obtain ⟨hb,hw,t,_,ht,_⟩ := hr R (Int.le_refl _)
    exact ⟨R,t,hb,hw,ht⟩
  rintro ⟨X,t,hb,hw,hd⟩
  exact ⟨(test_positive (detects_iff.mp hd).2.2).1,t,(detects_sound hb hw hd).2⟩

#print axioms detects_iff
#print axioms Snapshot.detects
#print axioms detects_sound
#print axioms detects_unique
#print axioms Panel.detects_iff
#print axioms detects_eventually
#print axioms detects_tail_iff

end LangtonsAnt.FreshPieces.Fold
