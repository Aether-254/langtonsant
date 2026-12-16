import LedgeCheck
import BrinkColumn

/-!
A globally protected floor starting at A, and a roof on [X,X+q).
Unlike a Sloped.Frame, the history does not even mention cells west
of A. We construct a full frame only at cuts whose margin is paid.
-/
namespace LangtonsAnt.Twelve.Energy.Ledge
open Sloped DiagonalStrip EastExcursionReplay
open WidthTen (pairStep)
open Brink (Trail)

structure Zone (s : State) (A X B : Int) (q : Nat) : Prop where
  west : s.pos.1 < X-4
  fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  margin : A ≤ X-1
  low : ∀ i, A ≤ (run s i).pos.1 → B ≤ weight (run s i).pos
  high : ∀ i, X ≤ (run s i).pos.1 → (run s i).pos.1 < X+q → weight (run s i).pos ≤ B+12

variable {s : State} {A X Y B : Int} {q q' t a S : Nat} {r : Item}

theorem Zone.later (g : Zone s A X B q) (hx : X ≤ Y) (h : Y+q' ≤ X+q) :
    Zone s A Y B q' :=
  ⟨by have := g.west;omega,fun p hp => g.fresh p (by omega),g.axis,
    by have := g.margin;omega,g.low,fun i hl hu => g.high i (by omega) (by omega)⟩

theorem Zone.frame (g : Zone s A X B q) (f : Trail A s X B t) (hx : X ≤ Y) (ha : A ≤ Y-5) :
    Frame s Y B t := by
  refine ⟨by have := g.west;omega,fun p hp => g.fresh p (by omega),g.axis,?_⟩
  intro i hi hb
  exact ⟨g.low i (by omega),fun hy => (f i hi (by omega)).2 (by omega)⟩

theorem Zone.contact (g : Zone s A X B q) : Brink.Excludes true s X B q := by
  intro i x h hx hy _ hc
  have := g.margin
  have hl := g.low i (by omega)
  simp only [inBand,Bool.and_eq_true,decide_eq_true_eq]
  by_cases he : x < q
  · have := g.high i (by omega) (by omega)
    omega
  · simp only [Brink.stop,he,ite_false,ite_true,beq_iff_eq] at hc
    split at hc <;> first | contradiction | omega

theorem Zone.step_to (g : Zone s A X B q) (hq : 0 < q) (f : Trail A s X B t)
    (hx : (run s (t+1)).pos.1 ≤ X) : Trail A s X B (t+1) := by
  intro j hj hw
  by_cases he : j=t+1
  · subst j
    exact ⟨g.low _ hw,fun hx' => g.high _ hx' (by omega)⟩
  exact f j (by omega) hw

theorem Zone.pair (g : Zone s A X B q) (hq : 0 < q) (f : Trail A s X B t)
    (hx : (run s t).pos.1 = X) (hd : (run s t).dir.horizontal = true) :
    Trail A s X B (t+2) ∧ B ≤ weight (run s (t+2)).pos ∧ weight (run s (t+2)).pos ≤ B+12 := by
  have hx' : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have f' := g.step_to hq f (Int.le_of_eq hx')
  have hv : (run s (t+1)).dir.horizontal = false := by
    change (turn ((run s t).board (run s t).pos) (run s t).dir).horizontal = false
    cases he : (run s t).dir <;> rw [he] at hd <;>
      first | contradiction | cases (run s t).board (run s t).pos <;> rfl
  have := g.margin
  have hi := f' _ (Nat.le_refl _) (by omega)
  have hh := hi.2 (by omega)
  have hp := g.axis.trans (axisParity_run s (t+1)).symm
  simp only [axisParity,hv,Bool.false_eq_true,ite_false,Int.add_zero] at hp
  have hi' : B ≤ weight (run s (t+2)).pos ∧ weight (run s (t+2)).pos ≤ B+12 := by
    change B ≤ weight (move (run s (t+1)).pos (run s (t+2)).dir) ∧
      weight (move (run s (t+1)).pos (run s (t+2)).dir) ≤ B+12
    unfold weight at hp hi hh ⊢
    cases (run s (t+2)).dir <;> simp only [move] <;> omega
  have prev : Brink.Past A s X B (t+2) := fun i hi => f' i (by omega)
  exact ⟨prev.add hi',hi'⟩

structure Waiting (s : State) (X B : Int) (r : Item) (t a : Nat) : Prop where
  small : a < 8192
  col : ColMask X B (run s t).board a
  tape : Tape (X+1) B (run s t).board r.z
  xpos : (run s t).pos.1 < X ∨ ((run s t).pos.1=X ∧ (run s t).dir=.east)
  bit : ∃ k, (2 ≤ phase r → Flag k X B (run s t)) ∧ (r.west k).testBit a = true

def Here (s : State) (X B : Int) (r : Item) (t : Nat) : Prop :=
  ∃ a, AtRight s X B ⟨r.z,r.l⟩ t a ∨ Waiting s X B r t a

theorem Here.bound (h : Here s X B r t) : (run s t).pos.1 ≤ X+1 := by
  obtain ⟨_,h|h⟩ := h
  · have := h.xpos; omega
  · have := h.xpos; omega

theorem across (g : Zone s A X B q) (hq : 0 < q) (f : Trail A s X B t)
    (hpay : A+phase r ≤ X-3) (ha : a < 8192) (hS : S.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hx : (run s t).pos.1 = X) (hd : (run s t).dir.horizontal = true)
    (ht : transfer S r (weight (run s t).pos-B) (run s t).dir = true) :
    Trail A s X B (t+2) ∧ Here s X B r (t+2) := by
  obtain ⟨f',h₂⟩ := g.pair hq f hx hd
  have h := f _ (Nat.le_refl _) (by omega)
  have hx' : (run s (t+1)).pos.1 = X := (same_x_after_turn hd).trans hx
  have h₁ := f' (t+1) (by omega) (by omega)
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd ⟨h.1,h.2 (by omega)⟩ ⟨h₁.1,h₁.2 (by omega)⟩ h₂
  obtain ⟨ha',hA'⟩ := transfer_sound ht hS ha (by omega) hv hg
  let out := pairStep a (weight (run s t).pos-B) (run s t).dir
  refine ⟨f',out.1,?_⟩
  change (run s (t+2)).pos.1=X+WidthTen.dx out.2.2 at hx'
  change (run s (t+2)).dir=out.2.2 at hd'
  change out.2.2.horizontal=true at hh
  change weight (run s (t+2)).pos-B=out.2.1 at hy'
  change (r.target out.2.2 out.2.1).testBit out.1=true at hA'
  cases he : out.2.2 <;> rw [he] at hh hx' hd' hA'
  · contradiction
  · exact Or.inl ⟨ha',hc',hz',hx',hd',by rw [hy']; exact hA'⟩
  · contradiction
  · change (run s (t+2)).pos.1=X+(-1) at hx'
    refine Or.inr ⟨ha',hc',hz',Or.inl (by omega),arrival (weight (run s (t+2)).pos-B),?_,?_⟩
    · intro hp
      exact (g.frame f' (Int.le_refl _) (by omega)).arrive (Nat.le_refl _) (by omega) hd'
    · rw [hy']; exact hA'

private theorem port (g : Zone s A X B q) (f : Trail A s X B t)
    (hx : (run s t).pos.1 = X) (he : (run s t).dir=.east) :
    weight (run s t).pos-B ∈ ports := by
  have := g.margin
  cases t with
  | zero => rw [run_zero] at hx; have := g.west; omega
  | succ t =>
    have hm : (run s (t+1)).pos = move (run s t).pos .east := by rw [←he];rfl
    have hw : weight (run s (t+1)).pos = weight (run s t).pos+1 := by
      rw [hm]; simp [weight,move]; omega
    have hp := g.axis.trans (axisParity_run s (t+1)).symm
    simp only [axisParity,he,Direction.horizontal,ite_true] at hp
    have hx' : (run s (t+1)).pos.1 = (run s t).pos.1+1 := by rw [hm];rfl
    have hl := g.low t (by omega)
    have hh := (f _ (Nat.le_refl _) (by omega)).2 (by omega)
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem Waiting.advance (w : Waiting s X B r t a)
    (g : Zone s A X B q) (hq : 0 < q) (f : Trail A s X B t)
    (hpay : A+phase r ≤ X-3) (hl : left r = true) :
    ∃ v, t < v ∧ Trail A s X B v ∧ Here s X B r v := by
  obtain ⟨k,hf,hbit⟩ := w.bit
  rcases w.xpos with hw | ⟨hx,hd⟩
  · have hpos : (run s (t+1)).pos.1 < X ∨
        ((run s (t+1)).pos.1=X ∧ (run s (t+1)).dir=.east) := by
      by_cases he : (run s (t+1)).pos.1 < X
      · exact .inl he
      have h := eastEntry_positions (cut:=X-1) (s:=s) (t:=t) ⟨by omega,by omega⟩
      exact .inr ⟨by omega,h.2.2⟩
    have f' := g.step_to hq f (by omega)
    have hc : ColMask X B (run s (t+1)).board a := by
      intro z hz h₁ h₂
      change flip (run s t).board (run s t).pos z = _
      rw [flip_other _ (by intro he;subst z;omega)]
      exact w.col _ hz h₁ h₂
    refine ⟨t+1,by omega,f',a,Or.inr ⟨w.small,hc,w.tape.west (by omega),hpos,k,?_,hbit⟩⟩
    intro hp
    exact flagAdvance (hf hp) (g.frame f' (Int.le_refl _) (by omega)) (Nat.le_refl _) hw
  · have hp := port g f hx hd
    have hs : ∃ S, S.testBit a = true ∧ transfer S r (weight (run s t).pos-B) .east = true := by
      rw [left] at hl
      split at hl
      next he =>
        have hg := flagExit (hf he) (g.frame f (Int.le_refl _) (by omega))
          (Nat.le_refl _) hd hx hp (w.col.join w.tape w.small)
        exact leftCheck_sound hl w.small hbit hp hg
      next =>
        have bit : (allWest r).testBit a = true := by
          cases k <;> simp only [Item.west] at hbit <;> simp [allWest,hbit]
        have hn : allWest r ≠ 0 := by intro hz; simp [hz] at bit
        simp only [Bool.or_eq_true,beq_iff_eq,hn,false_or] at hl
        exact ⟨_,bit,List.all_eq_true.mp hl _ hp⟩
    obtain ⟨S,hS,htr⟩ := hs
    rw [←hd] at htr
    exact ⟨t+2,by omega,across g hq f hpay w.small hS w.col w.tape hx (by rw [hd]; rfl) htr⟩

#print axioms Waiting.advance
end LangtonsAnt.Twelve.Energy.Ledge
