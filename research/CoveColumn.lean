import CoveWaiting

namespace LangtonsAnt.Twelve.Energy.Cove
open WidthTen (pairStep pull_test)
open Sill DiagonalStrip EastExcursionReplay

theorem high_sound {S T a : Nat} {u : Bool} (hc : high S T u = true)
    (ha : a < 8192) (hS : S.testBit a = true) (hu : a.testBit 12 = u) :
    T.testBit (a ^^^ 2^12) = true := by
  have h := congrArg (fun m => Nat.testBit m a) (beq_iff_eq.mp hc)
  simpa only [Nat.testBit_and,hS,guardBits_test ha hu,Bool.true_and,pull_test hu] using h

/-- Keep the exact input set: the overhang clause checks the same
filtered set that the ordinary pair handler uses. -/
theorem left_sound {r : Item} {a : Nat} {k : Kind} {e : Int}
    (hc : leftCheck r = true) (ha : a < 8192)
    (hbit : (r.west k).testBit a = true) (he : e ∈ ports)
    (hg : licensed k (2^13*r.z+a) e.toNat = true) :
    (inputs r (tailSig r.z) e.toNat).testBit a = true ∧
      transfer (inputs r (tailSig r.z) e.toNat) r e .east = true := by
  have hn : r.low ||| r.mid ||| r.top ||| r.l.w ≠ 0 := by
    intro hz
    have hx := congrArg (fun m => Nat.testBit m a) hz
    cases k <;> simp only [Item.west] at hbit <;> simp [hbit] at hx
  have hp : r.west k ≠ 0 := by intro h;simp [h] at hbit
  have hw : (candidates (r.west k) k (tailSig r.z) e.toNat).testBit a = true := by
    rw [candidates,ite_eq_right hp,Nat.testBit_and,hbit,vector_exact k ha,hg]
    rfl
  let S := inputs r (tailSig r.z) e.toNat
  have hs : S.testBit a = true := by
    cases k <;> simp only [Item.west] at hw <;> simp [S,inputs,hw]
  have hS : S ≠ 0 := by intro h;simp [h] at hs
  simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,hn,false_or] at hc
  refine ⟨hs,?_⟩
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc e he)).resolve_left
    (fun h => hS (beq_iff_eq.mp h))

def Extra (r : Item) (A : Nat) (h : Int) (d : Direction) : Prop :=
  r.q = 2 → h = 12 → high A r.top (d == .east) = true

variable {s : State} {X B : Int} {t a A : Nat} {r : Item}

/-- At a high vertical contact the next step is forced west. Its
second flip is strictly outside the recorded leading column. -/
theorem overhang (g : Zone s X B r.q) (f₁ : Frame s X B (t+1))
    (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (hu : weight (run s t).pos ≤ B+12) (hh : B+12 < weight (run s (t+1)).pos)
    (extra : Extra r A (weight (run s t).pos-B) (run s t).dir) :
    Frame s X B (t+2) ∧ Here s X B r (t+2) := by
  have hx₁ : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have hq : r.q=2 := by
    have := g.cap
    have := g.high (t+1)
    omega
  have hm : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  have hn : (run s (t+1)).dir=.north ∧ weight (run s t).pos-B=12 ∧
      weight (run s (t+1)).pos=B+13 := by
    rw [hm] at hh hx₁ ⊢
    cases he : (run s (t+1)).dir <;> rw [he] at hh hx₁ <;>
      simp [move,weight] at hu hh hx₁ ⊢ <;> omega
  obtain ⟨hn,hy,hy₁⟩ := hn
  have hd₂ : (run s (t+2)).dir=.west := by
    have he : (run s (t+2)).dir=.west ∨ (run s (t+2)).dir=.east := by
      change turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = .west ∨
        turn ((run s (t+1)).board (run s (t+1)).pos) (run s (t+1)).dir = .east
      rw [hn]
      cases (run s (t+1)).board (run s (t+1)).pos <;> decide
    rcases he with he | he
    · exact he
    have h : (run s (t+2)).pos = move (run s (t+1)).pos .east := by rw [←he];rfl
    have := g.high (t+2) (by rw [h]; simp only [move]; omega)
    rw [h] at this
    simp only [move,weight] at this hy₁
    omega
  have hm₂ : (run s (t+2)).pos = move (run s (t+1)).pos .west := by rw [←hd₂];rfl
  have hx₂ : (run s (t+2)).pos.1=X-1 := by rw [hm₂]; simp only [move,hx₁]
  have hy₂ : weight (run s (t+2)).pos-B=12 := by
    rw [hm₂]; simp only [move,weight] at hy₁ ⊢; omega
  have hbit : a.testBit 12 = ((run s t).dir == .east) := by
    change turn ((run s t).board (run s t).pos) (run s t).dir=.north at hn
    rw [hc _ hx (by omega) hu,hy] at hn
    change turn (a.testBit 12) (run s t).dir=.north at hn
    cases d : (run s t).dir <;> rw [d] at hn hd <;>
      cases e : a.testBit 12 <;> rw [e] at hn <;> first | contradiction | rfl
  have ha' : a ^^^ 2^12 < 8192 := Nat.xor_lt_two_pow (n:=13) ha (by decide)
  have hc' : ColMask X B (run s (t+2)).board (a ^^^ 2^12) := by
    have h := hc.flip_here hx (by omega) hu
    rw [hy] at h
    intro z h₀ h₁ h₂
    change flip (run s (t+1)).board (run s (t+1)).pos z = _
    rw [flip_other _ (by intro he;subst z;omega)]
    exact h z h₀ h₁ h₂
  have f₂ : Frame s X B (t+2) := g.step_to f₁ (by change (run s (t+2)).pos.1 ≤ X; omega)
  refine ⟨f₂,_,Or.inr ⟨ha',hc',(hz.west (p:=(run s t).pos) (by omega)).west
    (p:=(run s (t+1)).pos) (by omega),.inl (by omega),_,f₂.arrive (Nat.le_refl _) hx₂ hd₂,?_⟩⟩
  rw [hy₂]
  exact high_sound (extra hq hy) ha hA hbit

theorem ordinary (f₁ : Frame s X B (t+1)) (f : Frame s X B t)
    (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (hu : weight (run s t).pos ≤ B+12)
    (ht : transfer A r (weight (run s t).pos-B) (run s t).dir = true)
    (hh : ¬ B+12 < weight (run s (t+1)).pos) :
    Frame s X B (t+2) ∧ Here s X B r (t+2) ∧ (run s (t+2)).pos.1 ≠ X := by
  have hx₁ : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have h := And.intro (f.guard t (by omega) (by omega)).1 hu
  have h₁ := And.intro (f₁.guard (t+1) (by omega) (by omega)).1 (Int.le_of_not_gt hh)
  have hv : (run s (t+1)).dir.horizontal = false := by
    change (turn ((run s t).board (run s t).pos) (run s t).dir).horizontal = false
    cases he : (run s t).dir <;> rw [he] at hd <;>
      first | contradiction | cases (run s t).board (run s t).pos <;> rfl
  have hp := f.axis.trans (axisParity_run s (t+1)).symm
  simp only [axisParity,hv,Bool.false_eq_true,ite_false,Int.add_zero] at hp
  have h₂ : B ≤ weight (run s (t+2)).pos ∧ weight (run s (t+2)).pos ≤ B+12 := by
    change B ≤ weight (move (run s (t+1)).pos (run s (t+2)).dir) ∧
      weight (move (run s (t+1)).pos (run s (t+2)).dir) ≤ B+12
    unfold weight at hp h₁ ⊢
    cases (run s (t+2)).dir <;> simp only [move] <;> omega
  have prev : Brink.Past (X-5) s (X+9) B (t+2) := fun i hi => f₁.guard i (by omega)
  have f' : Frame s X B (t+2) := ⟨f.west,f.fresh,f.axis,prev.add h₂⟩
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ := pair_step hc hz hx hd h h₁ h₂
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  let out := pairStep a (weight (run s t).pos-B) (run s t).dir
  refine ⟨f',⟨out.1,?_⟩,?_⟩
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
    refine Or.inr ⟨ha',hc',hz',Or.inl (by omega),_,f'.arrive (Nat.le_refl _) (by omega) hd',?_⟩
    rw [hy']; exact hA'
  · have hm : (run s (t+2)).pos=move (run s (t+1)).pos (run s (t+2)).dir := rfl
    have hh' : (run s (t+2)).dir.horizontal=true := (congrArg Direction.horizontal hd').trans hh
    rw [hm]
    cases he : (run s (t+2)).dir <;> rw [he] at hh' <;>
      first | contradiction | simp only [move];omega

theorem across (g : Zone s X B r.q) (f : Frame s X B t)
    (ha : a < 8192) (hA : A.testBit a = true)
    (hc : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board r.z)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
    (hu : weight (run s t).pos ≤ B+12)
    (ht : transfer A r (weight (run s t).pos-B) (run s t).dir = true)
    (extra : Extra r A (weight (run s t).pos-B) (run s t).dir) :
    Frame s X B (t+2) ∧ Here s X B r (t+2) := by
  have hx' : (run s (t+1)).pos.1=X := (same_x_after_turn hd).trans hx
  have f₁ := g.step_to f (Int.le_of_eq hx')
  by_cases hh : B+12 < weight (run s (t+1)).pos
  · exact overhang g f₁ ha hA hc hz hx hd hu hh extra
  obtain ⟨f',h,_⟩ := ordinary f₁ f ha hA hc hz hx hd hu ht hh
  exact ⟨f',h⟩

theorem Waiting.advance (w : Waiting s X B r t a)
    (g : Zone s X B r.q) (f : Frame s X B t) (hl : left r = true) :
    ∃ v, t < v ∧ Frame s X B v ∧ Here s X B r v := by
  by_cases h : (run s t).pos.1 < X ∨ B+12 < weight (run s t).pos
  · exact ⟨t+1,by omega,w.step g f h⟩
  obtain ⟨hx,hd⟩ := w.xpos.resolve_left (by omega)
  have hd := hd.resolve_right (by omega)
  obtain ⟨k,hf,hbit⟩ := w.bit
  have hp := port f hx hd (by omega)
  have hg := flagExit hf f (Nat.le_refl _) hd hx hp (w.col.join w.tape w.small)
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨hS,htr⟩ := left_sound hc w.small hbit hp hg
  rw [←hd] at htr
  refine ⟨t+2,by omega,across g f w.small hS w.col w.tape hx (by rw [hd];rfl)
    (by omega) htr ?_⟩
  intro hq hy
  rw [hd,hy]
  simp only [hq,bne_self_eq_false,Bool.false_or] at hh
  exact hh

#print axioms Waiting.advance
end LangtonsAnt.Twelve.Energy.Cove
