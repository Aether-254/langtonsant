import BasinReedBounce

/-!
# A cofinal family in one signed orientation

For a finite start and an axial cap up to eleven, the absence of
an eventual angle bound is exactly the existence of arbitrarily far
first-defect records. A standard track has no such records.
-/
namespace LangtonsAnt.Basin.Reed
open Grid
open Cone (Far)

def Records (s : State) (w : Nat) (q : Bool) : Prop :=
  ∀ A : Int, ∃ x a X y, A≤x ∧ Breach s q x a X y ∧ Trigger s w q X y ∧ Cape.Bounce s q X y

variable {s : State} {w d : Nat} {q : Bool} {A : Int}

theorem records (hf : FiniteSupport s.board) (ht : Cap s w) (hw : w≤11)
    (hn : ¬∃ A, Angle s q A) : Records s w q := by
  intro A
  obtain ⟨B,hb,hc⟩ := DiagonalStrip.fresh_east_cut hf
  obtain ⟨x,a,X,y,hx,h⟩ := breach (A:=max A B) (q:=q) (by omega)
    (fun p hp => hc _ (by omega)) (ht.relax hw) (fun h => hn ⟨_,h⟩)
  exact ⟨x,a,X,y,by omega,h,h.trigger ht hw,h.bounce (ht.relax hw)⟩

theorem Records.east (h : Records s w q) : East s := by
  intro A
  obtain ⟨x,a,X,y,hx,b,_⟩ := h A
  obtain ⟨i,hi⟩ := b.start
  exact ⟨i,by rw [hi];exact hx⟩

theorem Records.no_angle (h : Records s w q) (hl : Angle s q A) : False := by
  obtain ⟨x,a,X,y,hx,b,_⟩ := h A
  have := b.fail
  have := hl hx (Int.le_of_lt b.right) b.start b.low
  omega

theorem Records.nonstandard (h : Records s w q) : ¬EventuallyStandard s := by
  intro hs
  obtain ⟨_,hl⟩ := standard_angle hs q
  exact h.no_angle hl

theorem records_iff (hf : FiniteSupport s.board) (ht : Cap s w) (hw : w≤11) :
    Records s w q ↔ ¬∃ A, Angle s q A :=
  ⟨fun h ⟨_,hl⟩ => h.no_angle hl,records hf ht hw⟩

theorem Cap.record (ht : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (he : East s) (hn : ¬EventuallyStandard s) :
    ∃ q, Far s q ∧ (Records s w q ∨ Records (rotateState (Grid.roll q) s) w (!q)) := by
  obtain ⟨q,hq⟩ := ht.far he
  refine ⟨q,hq,?_⟩
  by_cases hh : ∃ A, Angle s q A
  · obtain ⟨A,hA⟩ := hh
    exact .inr (records (finiteSupport_rotate hf _) (ht.rotate _) hw (fun ⟨_,hb⟩ =>
      hn (capture hf he hq hA hb)))
  exact .inl (records hf ht hw hh)

theorem Cap.records_iff (ht : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board) :
    ¬EventuallyStandard s ↔
    ∃ r q, let t := rotateState r s
           East t ∧ Far t q ∧ (Records t w q ∨ Records (rotateState (Grid.roll q) t) w (!q)) := by
  constructor
  · intro hn
    obtain ⟨r,he⟩ := facing s
    obtain ⟨q,hq,hh⟩ := (ht.rotate r).record hw (finiteSupport_rotate hf r) he (fun h => hn (restore h))
    exact ⟨r,q,he,hq,hh⟩
  rintro ⟨r,q,_,_,h|h⟩ hs
  · exact h.nonstandard (Reed.rotate hs r)
  exact h.nonstandard (Reed.rotate (Reed.rotate hs r) _)

def NoRecords (w : Nat) (q : Bool) : Prop :=
  ∀ {s : State}, FiniteSupport s.board → Cap s w → Records s w q → False

theorem Rebound.no_records (l : Rebound w d q) : NoRecords w q := by
  intro s _ ht h
  obtain ⟨x,a,X,y,_,_,e,u⟩ := h 0
  obtain ⟨N,he⟩ := h.east (X+d)
  exact l ht e u he

end LangtonsAnt.Basin.Reed
