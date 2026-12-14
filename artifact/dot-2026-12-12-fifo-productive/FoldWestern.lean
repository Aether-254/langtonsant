import FoldBounded

/-!
# Conversely, a translating tail makes the stream productive

Only one blank initial half-plane is needed. Infinitely many
black cells to its west are allowed. Use the true period for the
far cuts, then absorb the finitely many earlier cuts by increasing
the common bound to the first verified arrival time when necessary.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip

variable {s : State} {X Y : Int} {v : Point} {n B t T P : Nat} {l : List Int}

theorem bounded_west (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (h : Complete s (X+n) Y l t) (hp : Productive B l) :
    Bounded s X (max t B) := by
  have early (Z : Int) (hz : X≤Z) (hn : Z≤X+n) :
      ∃ W r u, Complete s Z W r u ∧ u≤t := by
    obtain ⟨W,r,u,hg⟩ := complete_exists (show s.pos.1<Z by omega)
      (fun p hx => hw p (by omega)) ⟨t,fun j hj => Int.le_trans hn (h.after hj)⟩
    refine ⟨W,r,u,hg,?_⟩
    by_cases he : Z=X+n
    · subst Z
      exact Nat.le_of_eq (hg.unique h).2.2
    exact Nat.le_of_lt (hg.order h (by omega))
  intro i
  by_cases hi : i<n
  · obtain ⟨_,_,_,hc,hj⟩ := early (X+i) (by omega) (by omega)
    obtain ⟨_,_,_,hg,hk⟩ := early (X+i+1) (by omega) (by omega)
    exact ⟨_,_,_,_,_,_,hc,hg,(hc.prepare (by omega)).1,by omega⟩
  have hv := (h.snapshot.bounded hp).mono (Nat.le_max_right t B) (i-n)
  rwa [show X+(n:Int)+((i-n:Nat):Int)=X+i by omega] at hv

theorem bounded_from_shift (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (h : HighwayFrom s T P v) (hm : 0<v.1) :
    ∃ B, Bounded s X B := by
  have hp : 0<P := by
    have hh := congrArg Prod.fst (h T (Nat.le_refl _)).1
    by_cases hz : P=0
    · rw [hz,Nat.add_zero] at hh
      simp only at hh
      omega
    omega
  let n := T+P
  have he : Panel s T P v (X+n) := by
    refine ⟨h,hm,hp,?_⟩
    intro j hj
    have := x_le_xstart_add_time s j
    dsimp only [n]
    omega
  obtain ⟨e,hl⟩ := he.last
  have hx := Snapshot.of_crossing
    (show s.pos.1<X+n by omega) (fun p hz => hw p (by omega))
    (Nat.succ_pos e) hl.1
  have hc := hx.of_last hl
  have ht := he.emits_test hc.white hc.emits
  have hg : Productive P (observed s (X+n) (e+1)).2 :=
    test_horizon_live ht (by omega)
  exact ⟨_,bounded_west hb hw hc hg⟩

theorem bounded_iff (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false) :
    (∃ B, Bounded s X B) ↔
      ∃ (T P : Nat) (v : Point), 0<v.1 ∧ 0<P ∧ HighwayFrom s T P v := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨T,v,P,hm,hp,_,_,hg,_⟩ := h.breakout
    exact ⟨T,P,v,hm,hp,hg⟩
  rintro ⟨_,_,_,hm,_,h⟩
  exact bounded_from_shift hb hw h hm

theorem Snapshot.eventual_iff (h : Snapshot s X Y l t) :
    (∃ B, Productive B l) ↔ LastEastCrossing s X (t-1) ∧
      ∃ (T P : Nat) (v : Point), 0<v.1 ∧ 0<P ∧ HighwayFrom s T P v := by
  rw [←bounded_iff h.before h.white]
  constructor
  · rintro ⟨B,hp⟩
    obtain ⟨hl,hb⟩ := h.productive_iff.mp hp
    exact ⟨hl,B,hb⟩
  rintro ⟨hl,B,hb⟩
  exact ⟨B,h.productive_iff.mpr ⟨hl,hb⟩⟩

#print axioms bounded_west
#print axioms bounded_from_shift
#print axioms bounded_iff
#print axioms Snapshot.eventual_iff

end LangtonsAnt.FreshPieces.Fold
