import FoldGap

/-!
# Bounded final-arrival gaps suffice

No bound on reset launches is assumed. A reset that started
before the first settled cut returns before that clock. Every
later reset pays four extra steps inside a single gap. Far enough
east the older resets disappear entirely.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip

variable {s : State} {X Y : Int} {B i t : Nat} {l : List Int}

theorem Bounded.gaps (h : Bounded s X B) : Gaps s X B := by
  intro j
  obtain ⟨_,_,_,_,_,_,hc,hg,_,ht⟩ := h j
  exact ⟨_,_,hc.final,hg.final,ht⟩

theorem Gaps.first (g : Gaps s X B) : ∃ t, Final s X t := by
  obtain ⟨t,_,h,_⟩ := g 0
  rw [Int.natCast_zero,Int.add_zero] at h
  exact ⟨t,h⟩

theorem Gaps.reset (g : Gaps s X B) (h : Final s X t)
    {u : Nat} (hg : Complete s (X+i) Y l u) : Settled (max t B) l := by
  apply hg.settled_iff.mpr
  intro a r hf
  by_cases ha : a<t
  · have := hf.omits h ha
    omega
  have := g.slack h hf (by omega)
  omega

theorem Gaps.strict (g : Gaps s X B) (h : Final s X t)
    {u : Nat} (hg : Complete s (X+i) Y l u)
    (hi : s.pos.1+t<X+i) : Settled (B-4) l := by
  apply hg.settled_iff.mpr
  intro a r hf
  have hx := x_le_xstart_add_time s (a+1)
  have hy : X+i≤(run s (a+1)).pos.1 := hf.enter.2
  have := g.slack h hf (by omega)
  omega

theorem Gaps.bounded (g : Gaps s X B) (hb : s.pos.1<X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) (h : Final s X t) :
    Bounded s X (max t B) := by
  intro j
  obtain ⟨_,_,hc,hg,ht⟩ := g j
  have hv := hc.complete (by omega) (fun p hp => hw p (by omega))
  have hu := hg.complete (by omega) (fun p hp => hw p (by omega))
  exact ⟨_,_,_,_,_,_,hv,hu,g.reset h hv,by omega⟩

theorem Gaps.tail (g : Gaps s X B) (hb : s.pos.1<X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) (h : Final s X t) :
    Bounded s (X+t) B := by
  intro j
  rw [Int.add_assoc,←Int.natCast_add]
  obtain ⟨_,_,hc,hg,ht⟩ := g (t+j)
  have hv := hc.complete (by omega) (fun p hp => hw p (by omega))
  have hu := hg.complete (by omega) (fun p hp => hw p (by omega))
  have hs := g.strict h hv (by omega)
  exact ⟨_,_,_,_,_,_,hv,hu,(hs.stable (Nat.sub_le _ _)).1,ht⟩

theorem Gaps.breakout (g : Gaps s X B) (hb : s.pos.1<X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false) :
    ∃ (T : Nat) (v : Point) (P : Nat), 0<v.1 ∧ 0<P ∧ v.1.toNat≤capacity B ∧
      P≤B*capacity B ∧ HighwayFrom s T P v ∧ NoShorter s P := by
  obtain ⟨_,h⟩ := g.first
  exact (g.tail hb hw h).breakout

theorem gaps_iff (hb : s.pos.1<X) (hw : ∀ p : Point, X≤p.1 → s.board p=false) :
    (∃ B, Gaps s X B) ↔
      ∃ (T P : Nat) (v : Point), 0<v.1 ∧ 0<P ∧ HighwayFrom s T P v := by
  rw [←bounded_iff hb hw]
  constructor
  · rintro ⟨_,g⟩
    obtain ⟨_,h⟩ := g.first
    exact ⟨_,g.bounded hb hw h⟩
  rintro ⟨_,h⟩
  exact ⟨_,h.gaps⟩

#print axioms Gaps.reset
#print axioms Gaps.strict
#print axioms Gaps.tail
#print axioms Gaps.breakout
#print axioms gaps_iff

end LangtonsAnt.FreshPieces.Fold
