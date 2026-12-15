import BasinTierCounts

/-!
# Nested checks at first arrivals

A clean width-w test concerns only queries strictly before the
first arrival at X+w. Widths 1, 3, 9 have their own stopping times.
The clean prefix can be shortened to any smaller width. A failure
requires an actual query whose initial color was black.
-/
namespace LangtonsAnt.Basin.Tier
open Spray

def Spot (s : State) (N : Nat) (X : Int) (w : Nat) :=
  ∃ i, i<N ∧ X≤(run s i).pos.1 ∧ (run s i).pos.1<X+w ∧ s.board (run s i).pos=true

def Pass (s : State) (N : Nat) (X : Int) (w : Nat) :=
  ∃ r, r≤N ∧ First s (X+w) r ∧ ¬Spot s r X w

structure Offer (s : State) (N : Nat) (X : Int) (b : Nat) (fee : Nat → Nat) : Prop where
  heights : ∀ {k}, Group s N X k → k≤b
  black : ∀ w, Spot s N X w → 1≤fee w

variable {s : State} {N M w k r : Nat} {X Z : Int} {b : Nat} {fee : Nat → Nat}

theorem Spot.mono (h : Spot s M X k) (ht : M≤N) (hw : k≤w) :
    Spot s N X w := by
  obtain ⟨i,hi,hl,hu,hb⟩ := h
  exact ⟨i,by omega,hl,by omega,hb⟩

theorem Pass.nested (h : Pass s N X w) (hs : s.pos.1<X) (hw : k≤w) :
    Pass s N X k := by
  obtain ⟨r,hr,hh,ht⟩ := h
  obtain ⟨j,hj,hf⟩ := crossing (by omega : s.pos.1<X+k)
    (by have := hh.1;omega : X+k≤(run s r).pos.1)
  exact ⟨j,by omega,hf,fun h => ht (h.mono hj hw)⟩

theorem pass_or_spot (hs : s.pos.1<X) (he : X+w≤(run s N).pos.1) :
    Pass s N X w ∨ Spot s N X w := by
  obtain ⟨r,hr,hh⟩ := crossing (by omega : s.pos.1<X+w) he
  by_cases h : Spot s r X w
  · exact .inr (h.mono hr (Nat.le_refl _))
  · exact .inl ⟨r,hr,hh,h⟩

theorem local_replay (hh : First s (X+w) r) (hc : ¬Spot s r X w)
    (i : Nat) (hi : i≤r) : (run s i).pos=(run (Erased s X) i).pos := by
  have eq : ∀ j, j<r → s.board (run s j).pos=(Erased s X).board (run s j).pos := by
    intro j hj
    unfold Spray.Erased
    dsimp only
    split
    · rename_i hx
      exact Bool.eq_false_iff.mpr (fun h => hc ⟨j,hj,hx,hh.2 j hj,h⟩)
    · rfl
  exact (replay (s:=s) (b:=Erased s X) rfl rfl eq i hi).1

theorem Group.recover (hg : Group (Erased s X) r Z k) (hr : r≤N)
    (hh : First s (X+w) r) (hc : ¬Spot s r X w) : Group s N Z k := by
  obtain ⟨ys,hn,hl,ha⟩ := hg
  refine ⟨ys,hn,hl,?_⟩
  intro y hy
  obtain ⟨i,hi,hp⟩ := ha _ hy
  exact ⟨i,by omega,(local_replay hh hc i (by omega)).trans hp⟩

theorem Pass.replay (h : Pass s N X w) (hs : s.pos.1<X)
    (claim : ∀ (a : State) (t : Nat), a.pos.1<X → Clear a X →
      X+w≤(run a t).pos.1 → Group a t X k) :
    Group s N X k := by
  obtain ⟨r,hr,hh,hc⟩ := h
  have he : X+w≤(run (Erased s X) r).pos.1 := by
    rw [←local_replay hh hc _ (Nat.le_refl _),hh.1];omega
  exact (claim (Erased s X) _ hs (clean s X) he).recover hr hh hc

theorem pay_one (h : Pass s N X 1) (hs : s.pos.1<X) : Group s N X 3 := by
  apply h.replay hs
  intro a t ha hc he
  exact three ha (fun p h _ => hc p h) (by omega)

theorem pay_three (h : Pass s N X 3) (hs : s.pos.1<X) : Group s N X 5 := by
  apply h.replay hs
  intro a t ha hc he
  exact five ha (fun p h _ => hc p h) (by omega)

theorem pay_nine (h : Pass s N X 9) (hs : s.pos.1<X) : Group s N X 6 := by
  apply h.replay hs
  intro a t ha hc he
  exact six ha hc (by omega)

theorem Offer.one (h : Offer s N X b fee) (hs : s.pos.1<X) (he : X+1≤(run s N).pos.1) :
    3≤b+fee 1 := by
  rcases pass_or_spot (w:=1) hs (by omega : X+(1:Nat)≤(run s N).pos.1) with ha|ha
  · have := h.heights (pay_one ha hs);omega
  · have := h.heights (pair hs (by omega))
    have := h.black _ ha
    omega

theorem Offer.three (h : Offer s N X b fee) (hs : s.pos.1<X) (he : X+3≤(run s N).pos.1) :
    5≤b+fee 1+2*fee 3 := by
  rcases pass_or_spot (w:=3) hs (by omega : X+(3:Nat)≤(run s N).pos.1) with ha|ha
  · have := h.heights (pay_three ha hs);omega
  · have := h.one hs (by omega)
    have := h.black _ ha
    omega

theorem Offer.nine (h : Offer s N X b fee) (hs : s.pos.1<X) (he : X+9≤(run s N).pos.1) :
    6≤b+fee 1+2*fee 3+fee 9 := by
  rcases pass_or_spot (w:=9) hs (by omega : X+(9:Nat)≤(run s N).pos.1) with ha|ha
  · have := h.heights (pay_nine ha hs);omega
  · have := h.three hs (by omega)
    have := h.black _ ha
    omega

end LangtonsAnt.Basin.Tier
