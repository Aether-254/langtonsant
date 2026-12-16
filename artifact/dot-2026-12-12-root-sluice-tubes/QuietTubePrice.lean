import QuietInkArea

/-!
# The exact temporal charge of a tube

The four slots before and after the central 4D snapshots each
contribute at least one black point. The central block contributes
at least two per slot. A common surrounding window admits the same
lower bound without knowing which phase the pair used.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (Cross Fresh)
open BoardTrace (coord)

variable {s : State} {b : Bool} {X : Int} {n t D a z : Nat} {p q : Point}

theorem first_four (hf : Fresh s b X) (ht : Tube s b X n D t p q) :
    4≤area (stripe s b X) (t-3) (t+1) := by
  have hr := ht.room
  have hh := lower (a:=t-3) (z:=t+1) (k:=1) (f:=stripe s b X)
    (by
      intro m hm hu
      rcases ht.prior with h|h
      · exact one hf ht.left (h m (by omega) (by omega))
      exact one hf ht.right (h m (by omega) (by omega)))
  omega

theorem core (hf : Fresh s b X) (ht : Tube s b X n D t p q) :
    8*D≤area (stripe s b X) (t+1) (t+4*D+1) := by
  have hh := lower (a:=t+1) (z:=t+4*D+1) (k:=2) (f:=stripe s b X)
    (by
      intro m hm hu
      exact two hf ht.left ht.right ht.distinct
        (ht.first m hm (by omega)) (ht.second m hm (by omega)))
  omega

theorem last_four (hf : Fresh s b X) (ht : Tube s b X n D t p q) :
    4≤area (stripe s b X) (t+4*D+1) (t+4*D+5) := by
  have hh := lower (a:=t+4*D+1) (z:=t+4*D+5) (k:=1) (f:=stripe s b X)
    (by
      intro m hm hu
      rcases ht.after with h|h
      · exact one hf ht.left (h m hm (by omega))
      exact one hf ht.right (h m hm (by omega)))
  omega

theorem toll (hf : Fresh s b X) (ht : Tube s b X n D t p q) :
    8*D+8≤area (stripe s b X) (t-3) (t+4*D+5) := by
  have := first_four hf ht
  have := core hf ht
  have := last_four hf ht
  rw [append _ (by omega : t-3≤t+1) (by omega),
    append _ (by omega : t+1≤t+4*D+1) (by omega)]
  omega

theorem persistent (hf : Fresh s b X) (hc : Cross s b X n) :
    ∃ p q : Point, p≠q ∧ coord b p=X ∧ coord b q=X ∧ checkerSign p=checkerSign q ∧
      ∀ m, n+2≤m+2*Loans.depth s b X n → m+1≤n+2*Loans.depth s b X n →
        p∈newInk s m ∧ q∈newInk s m := by
  obtain ⟨t,p,q,ht⟩ := tube hf hc
  refine ⟨p,q,ht.distinct,ht.left,ht.right,ht.same,?_⟩
  intro m ha hz
  have := ht.low
  have := ht.high
  exact ⟨member.mpr ⟨hf _ ht.left,ht.first m (by omega) (by omega)⟩,
    member.mpr ⟨hf _ ht.right,ht.second m (by omega) (by omega)⟩⟩

theorem time (hf : Fresh s b X) (hc : Cross s b X n)
    (ha : a+2*Loans.depth s b X n+4≤n ∨ a=0)
    (hz : n+2*Loans.depth s b X n+6≤z) :
    8*Loans.depth s b X n+8≤area (stripe s b X) a z := by
  obtain ⟨t,p,q,ht⟩ := tube hf hc
  have := ht.low
  have := ht.high
  exact Nat.le_trans (toll hf ht) (subwindow _ (by omega) (by omega) (by omega))

end LangtonsAnt.BlackCountBound.Sluice.Tubes
