import SignBridgeSpan

/-!
# Colors and clock margins

The left read is white, all snapshots strictly after the left read
through the right one have the site's bit black, and the right read
turns it white again. Radius R is the closed sup-norm square.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus Onset.Cost

variable {s : State} {i j k T n a b N R P : Nat} {p : Point}

theorem inner (h : Next s i j) (hk : i<k) (hl : k≤j) :
    (run s k).board (run s i).pos=(!readColor s i) := by
  have hh := hold (s:=s) (p:=(run s i).pos) hk
    (fun t ht hu => h.clear t ht (by omega))
  rw [hh]
  exact flip_same _ _

theorem span_iff : Span s n i j ↔ Next s i j ∧ i<n ∧ n≤j ∧ readColor s i=false := by
  constructor
  · intro h
    have hb := h.ink
    rw [inner h.toNext h.left h.right] at hb
    exact ⟨h.toNext,h.left,h.right,by simpa using hb⟩
  rintro ⟨h,hi,hj,hw⟩
  exact ⟨h,hi,hj,by rw [inner h hi hj,hw];rfl⟩

theorem Span.white (h : Span s n i j) : readColor s i=false := (span_iff.mp h).2.2.2

theorem Span.through (h : Span s n i j) (hi : i<k) (hj : k≤j) :
    (run s k).board (run s i).pos=true := by rw [inner h.toNext hi hj,h.white];rfl

theorem Span.black (h : Span s n i j) : readColor s j=true := by
  rw [readColor,←h.same]
  exact h.through h.order (Nat.le_refl _)

theorem Span.beyond (h : Span s n i j) : (run s (j+1)).board (run s i).pos=false := by
  rw [h.same]
  change flip (run s j).board (run s j).pos (run s j).pos=false
  rw [flip_same,show (run s j).board (run s j).pos=true from h.black]
  rfl

theorem speed (s : State) (h : i≤j) (hh : j≤i+2*R) :
    Near (run s i).pos (run s j).pos R := by
  have he := positions (run s i) (j-i)
  rw [←run_add,Nat.add_sub_cancel' h] at he
  unfold Near at he ⊢
  omega

theorem Span.margins (h : Span s n i j) (hu : ¬Near (run s n).pos (run s i).pos R) :
    i+2*R<n ∧ n+2*R<j ∧ i+4*(R+1)≤j := by
  have hs : i+2*R<n := by
    apply Nat.lt_of_not_ge
    intro he
    have hx := speed s (Nat.le_of_lt h.left) he
    unfold Near at hu hx
    omega
  have ht : n+2*R<j := by
    apply Nat.lt_of_not_ge
    intro he
    rw [h.same] at hu
    exact hu (speed s h.right he)
  have hm := Wall.clock h.same
  omega

end LangtonsAnt.SignTrace.Grid.Local.Bridge
