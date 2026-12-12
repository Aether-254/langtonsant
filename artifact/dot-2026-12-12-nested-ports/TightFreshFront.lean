import NestedTables

/-!
# Disjoint alphabets for the fresh east and south frontiers

Record heights are measured relative to the lower wall. The first visit
to each distant east column has height 6, 8 or 10, whereas the first visit
to a distant south row has height 1, 3 or 5. Re-entries are *not* asserted
to satisfy these restrictions.
-/

namespace LangtonsAnt.WhiteBarrier.RecordCorner
open Nested

theorem first_east_six (s : State) (X B : Int) (ha : (B+1)%2 = axisParity s)
    (hx : s.pos.1 < X-10)
    (hw : ∀ p, zone 10 X B p → s.board p = false)
    (t : Nat) (ht : First s false X t)
    (hb : ∀ j, j ≤ t → B ≤ weight (run s j).pos) :
    6 ≤ weight (run s t).pos-B := by
  have := hb 0 (by omega)
  rw [run_zero] at this
  refine blocks10 (b:=0) ha (by omega) (by omega) ?_ (by decide +kernel) t ht hb
  intro p hp
  simp [hw p hp]

def FrontPort (u : Bool) (h : Int) : Prop :=
  if u then h = 1 ∨ h = 3 ∨ h = 5 else h = 6 ∨ h = 8 ∨ h = 10

theorem tight_front_ports (s : State) (hf : FiniteSupport s.board) (B : Int)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ A : Int, ∀ (u : Bool) (X : Int), A ≤ X → ∀ t, First s u X t →
      FrontPort u (weight (run s t).pos - B) ∧ Retreat s u X t := by
  obtain ⟨L,hL,hwhite⟩ := white_east hf
  obtain ⟨E,hE⟩ := tight_record_ports s hf B hs false
  obtain ⟨S,hS⟩ := tight_record_ports s hf B hs true
  have ha := tight_strip_axis s hf B 0 (fun j _ => hs j)
  refine ⟨max (max E S) (L+10),?_⟩
  intro u X hX t ht
  cases u with
  | true => exact hS X (by omega) t ht
  | false =>
    obtain ⟨hport,hr⟩ := hE X (by omega) t ht
    have h6 := first_east_six s X B ha (by omega) (fun p hp => hwhite p (by
      obtain ⟨_,hlo,hhi⟩ := hp; omega)) t ht (fun j _ => (hs j).1)
    refine ⟨?_,hr⟩
    simp [Port,FrontPort] at hport ⊢
    omega

/-- A south record immediately after an east record can only take
place through the two middle levels. -/
theorem consecutive_records (s : State) (hf : FiniteSupport s.board) (B : Int)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ A : Int, ∀ X Y : Int, A ≤ X → A ≤ Y → ∀ t,
      First s false X t → First s true Y (t+1) →
      weight (run s t).pos = B+6 ∧ weight (run s (t+1)).pos = B+5 := by
  obtain ⟨A,hA⟩ := tight_front_ports s hf B hs
  refine ⟨A,?_⟩
  intro X Y hX hY t ht ht'
  obtain ⟨he,_⟩ := hA false X hX t ht
  obtain ⟨hs',hr⟩ := hA true Y hY (t+1) ht'
  have hm : weight (run s (t+1)).pos =
      weight (run s t).pos + dy (run s (t+1)).dir := move_y _ _
  rw [hr.1] at hm
  simp only [FrontPort,arrival,dy,Bool.false_eq_true,↓reduceIte] at he hs' hm
  omega

#print axioms first_east_six
#print axioms tight_front_ports
#print axioms consecutive_records

end LangtonsAnt.WhiteBarrier.RecordCorner
