import BasinCapeBounce
import BasinCapeReport

/-!
# A fixed signed orientation has cofinally many failures

If both the chosen east and the transverse orientation had an
eventual slope bound, a standard strip would follow. Therefore
a hypothetically tight orbit supplies one orientation and one sign
with arbitrarily far first deficient ranks and forced bounces.
-/
namespace LangtonsAnt.Basin.Cape
open Grid
open Cone (Far Thin)

def Records (s : State) (q : Bool) : Prop :=
  ∀ A : Int, ∃ x a X y, A≤x ∧ Breach s q x a X y ∧ Single s q X y ∧ Bounce s q X y

variable {s : State} {q : Bool} {A B : Int}

theorem records (hf : FiniteSupport s.board) (ht : Tight s) (hn : ¬∃ A, Slope s q A) :
    Records s q := by
  intro A
  obtain ⟨B,hb,hc⟩ := DiagonalStrip.fresh_east_cut hf
  obtain ⟨x,a,X,y,hx,h⟩ := breach (A:=max A B) (q:=q) (by omega)
    (fun p hp => hc _ (by omega)) ht.thin (fun h => hn ⟨_,h⟩)
  exact ⟨x,a,X,y,by omega,h,h.single ht.thin,h.bounce ht.thin⟩

theorem Records.east (h : Records s q) : East s := by
  intro A
  obtain ⟨x,a,X,y,hx,b,_⟩ := h A
  obtain ⟨i,hi⟩ := b.start
  exact ⟨i,by rw [hi];exact hx⟩

theorem Records.no_slope (h : Records s q) (hl : Slope s q A) : False := by
  obtain ⟨x,a,X,y,hx,b,_⟩ := h A
  have := b.fail
  have := hl hx (Int.le_of_lt b.right) b.start b.low
  omega

theorem records_iff (hf : FiniteSupport s.board) (ht : Tight s) :
    Records s q ↔ ¬∃ A, Slope s q A :=
  ⟨fun h ⟨_,hl⟩ => h.no_slope hl,records hf ht⟩

theorem Tight.conflict (ht : Tight s) (hf : FiniteSupport s.board) (he : East s)
    (hq : Far s q) (hh : Slope s q A)
    (hr : Slope (rotateState (Grid.roll q) s) (!q) B) : False := by
  obtain ⟨X,b,hb⟩ := ridge hq hh hr
  obtain ⟨T,hu⟩ := east_final (X:=X) (B:=b) (q:=q) he
    (fun x y hx hy => by have := hb x y hx hy;omega)
  let r : Direction := if q then .west else .north
  have eq (p : Point) : weight (rotatePoint r p)=height q p := by
    unfold r
    cases q <;> simp [weight,rotatePoint,height,sign] <;> omega
  apply (ht.rotate r).nonstandard
  apply Twelve.Certified.span_thirteen_standard (finiteSupport_rotate hf r) b T
  intro n hn
  have hv : b≤height q (run s n).pos ∧ height q (run s n).pos≤b+10 :=
    hb _ _ (hu n hn) (by rw [At,sign_twice];exact ⟨n,rfl⟩)
  rw [rotate_run]
  simp only [rotateState,eq]
  omega

theorem Tight.record (ht : Tight s) (hf : FiniteSupport s.board) (he : East s) :
    ∃ q, Far s q ∧ (Records s q ∨ Records (rotateState (Grid.roll q) s) (!q)) := by
  obtain ⟨q,hq⟩ := ht.far he
  refine ⟨q,hq,?_⟩
  by_cases hh : ∃ A, Slope s q A
  · obtain ⟨A,hA⟩ := hh
    exact .inr (records (finiteSupport_rotate hf _) (ht.rotate _) (fun ⟨_,hb⟩ =>
      ht.conflict hf he hq hA hb))
  exact .inl (records hf ht hh)

theorem Tight.witness (ht : Tight s) (hf : FiniteSupport s.board) :
    ∃ t : State, ∃ q, FiniteSupport t.board ∧ Tight t ∧ Records t q := by
  obtain ⟨r,he⟩ := facing s
  have h₀ := ht.rotate r
  have h₁ := finiteSupport_rotate hf r
  obtain ⟨q,_,hh|hh⟩ := h₀.record h₁ he
  · exact ⟨_,_,h₁,h₀,hh⟩
  exact ⟨_,_,finiteSupport_rotate h₁ _,h₀.rotate _,hh⟩

end LangtonsAnt.Basin.Cape
