import BrinkCheck
import TwelveAsymPassage

/-!
Carry the already observed ribbon *forward*. This does not assume a
bound on all future visits to the right of the cut. A non-timeout step
that would leave the ribbon carries a geometrically protected wall.
-/
namespace LangtonsAnt.Twelve.Energy.Brink
open WidthTen (Outcome)
open Sloped

/-- On the last protected column the raw floor is known one column
farther west. Exclude only a *first* undershoot, using the past ribbon. -/
def Clean (s : State) (B : Int) (t : Nat) : Prop :=
  ∀ j, j < t → (run s t).pos.1 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos

structure Boundary (upper : Bool) (s : State) (X B : Int) (q : Nat) : Prop where
  low : ∀ i, X-5 ≤ (run s i).pos.1 → (upper = true ∨ (run s i).pos.1 < X+q) →
    Clean s B i → B ≤ weight (run s i).pos
  high : ∀ i, X ≤ (run s i).pos.1 → (upper = false ∨ (run s i).pos.1 < X+q) →
    weight (run s i).pos ≤ B+12

variable {s : State} {upper e : Bool} {X Y B : Int} {q q' t a b x h k : Nat}

theorem Boundary.later (g : Boundary upper s X B q) (hx : X ≤ Y) (hq : Y+q' ≤ X+q) :
    Boundary upper s Y B q' := by
  constructor
  · intro i hi hgate
    apply g.low i (by omega)
    exact hgate.imp_right (by omega)
  · intro i hi hgate
    apply g.high i (by omega)
    exact hgate.imp_right (by omega)

theorem Boundary.inside (g : Boundary upper s X B q)
    (hx : (run s t).pos.1 = X+x) (hy : weight (run s t).pos = B+h-1)
    (past : Clean s B t) (hc : stop upper q x h ≠ .timeout) : inBand h = true := by
  simp only [inBand,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hh : x < q
  · have hl := g.low t (by omega) (.inr (by omega)) past
    have hu := g.high t (by omega) (.inr (by omega))
    omega
  rw [stop,ite_eq_right hh] at hc
  cases upper
  · have hu := g.high t (by omega) (.inl rfl)
    simp only [Bool.false_eq_true,ite_false,beq_iff_eq] at hc
    split at hc <;> first | contradiction | omega
  · have hl := g.low t (by omega) (.inl rfl) past
    simp only [ite_true,beq_iff_eq] at hc
    split at hc <;> first | contradiction | omega

/-- A move of the cut can expose more western history to the triangle
gate. Keep the protected western edge A separate from the current cut X. -/
def Trail (A : Int) (s : State) (X B : Int) (t : Nat) : Prop :=
  ∀ i, i ≤ t → A ≤ (run s i).pos.1 →
    B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12)

variable {A U : Int}

def Past (A : Int) (s : State) (X B : Int) (t : Nat) : Prop :=
  ∀ i, i < t → A ≤ (run s i).pos.1 →
    B ≤ weight (run s i).pos ∧ (X ≤ (run s i).pos.1 → weight (run s i).pos ≤ B+12)

theorem Past.add (h : Past A s X B t)
    (hv : B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12) : Trail A s X B t := by
  intro j hj hx
  by_cases he : j=t
  · subst j
    exact ⟨hv.1,fun _ => hv.2⟩
  exact h _ (by omega) hx

abbrev Before (s : State) (X B : Int) (t : Nat) := Past (X-5) s X B t

private theorem mid_pos (ht : Tracks X B a b x h e s) (hx : 0 < x)
    (hh : inBand h = true) :
    let u := b.testBit (13*(x-1)+(h-1)) == e
    (step s).pos.1 = X+x ∧ weight (step s).pos = B+(shift h u : Nat)-1 := by
  have hp := ht.xpos
  have hy := ht.ypos
  simp only [inBand,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hc := ht.tape s.pos (by omega) (by omega) (by omega)
  rw [show (s.pos.1-(X+1)).toNat=x-1 by omega,
    show (weight s.pos-B).toNat=h-1 by omega] at hc
  have hd : (step s).dir = vertical (b.testBit (13*(x-1)+(h-1)) == e) := by
    change turn (s.board s.pos) s.dir = _
    rw [hc,ht.dir]
    cases b.testBit (13*(x-1)+(h-1)) <;> cases e <;> rfl
  have hm : (step s).pos = move s.pos (step s).dir := rfl
  rw [hm,hd]
  dsimp only
  cases b.testBit (13*(x-1)+(h-1)) == e <;>
    simp [vertical,shift,move,weight] at hy ⊢ <;> omega

/-- The upper threshold U for the history need not be the current
cut. Even an uncovered cut can receive a westward return from a
protected neighbour. -/
def TraceAt (A U : Int) (s : State) (X B : Int) (a t : Nat) : Outcome → Prop
  | .timeout => True
  | .wall => False
  | .seed => ∃ j, Subband.Embedded 13 B (run s j)
  | .west z y => ∃ j, t ≤ j ∧ Trail A s U B j ∧ (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B=y ∧ ColMask X B (run s j).board a ∧ Tape (X+1) B (run s j).board z

abbrev Trace (A : Int) (s : State) (X B : Int) (a t : Nat) := TraceAt A X s X B a t

abbrev Witness (s : State) (X B : Int) (a t : Nat) := Trace (X-5) s X B a t

private theorem TraceAt.earlier {i : Nat} {v : Outcome}
    (h : TraceAt A U s X B a t v) (hi : i ≤ t) : TraceAt A U s X B a i v := by
  cases v with
  | west z y =>
    obtain ⟨j,hj,hrest⟩ := h
    exact ⟨j,by omega,hrest⟩
  | _ => exact h

def Excludes (upper : Bool) (s : State) (X B : Int) (q : Nat) : Prop :=
  ∀ {t x h : Nat}, (run s t).pos.1 = X+x → weight (run s t).pos = B+h-1 →
    Clean s B t → stop upper q x h ≠ .timeout → inBand h = true

def ExcludesAt (upper : Bool) (s : State) (X B : Int) (q : Nat) : Prop :=
  ∀ {t x h : Nat}, (run s t).pos.1 = X+x → weight (run s t).pos = B+h-1 →
    (x = 0 → (run s t).dir = .west) → Clean s B t →
    stop upper q x h ≠ .timeout → inBand h = true

/-- Before returning, all replayed positions have been strictly
east of the cut and still inside the upper rim. -/
def Flight (s : State) (X B : Int) (u t : Nat) : Prop :=
  u ≤ t ∧ ∀ j, u ≤ j → j < t → X < (run s j).pos.1 ∧ weight (run s j).pos ≤ B+12

theorem Flight.next {u : Nat} (f : Flight s X B u t)
    (hx : X < (run s t).pos.1) (hh : weight (run s t).pos ≤ B+12) :
    Flight s X B u (t+1) := by
  refine ⟨by have := f.1; omega,?_⟩
  intro j hj ht
  by_cases he : j=t
  · subst j; exact ⟨hx,hh⟩
  exact f.2 j hj (by omega)

def ExcludesDuring (upper : Bool) (s : State) (X B : Int) (q u : Nat) : Prop :=
  ∀ {t x h : Nat}, Flight s X B u t → (run s t).pos.1 = X+x →
    weight (run s t).pos = B+h-1 → (x = 0 → (run s t).dir = .west) → Clean s B t →
    stop upper q x h ≠ .timeout → inBand h = true

theorem roll_during {u : Nat} (hA : A ≤ X) (g : ExcludesDuring upper s X B q u)
    (hf : Flight s X B u t) (hs : Past A s U B t)
    (ht : Tracks X B a b x h e (run s t)) (k : Nat) :
    TraceAt A U s X B a t (roll upper q k b x h e) := by
  induction k generalizing t b x h e with
  | zero => trivial
  | succ k ih =>
    rw [roll]
    have hpos := ht.xpos
    have hwt := ht.ypos
    have past : Clean s B t := fun j hj hx => (hs j hj (by omega)).1
    by_cases hh : inBand h = true
    case neg =>
      have he : stop upper q x h = .timeout :=
        Classical.byContradiction fun hn => hh (g hf hpos hwt (fun h => by rw [ht.dir,ht.west h];rfl) past hn)
      simp only [hh,Bool.not_false,ite_true,he]
      trivial
    simp only [hh,Bool.not_true,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
    have hi : B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+12 := by
      simp only [inBand,Bool.and_eq_true,decide_eq_true_eq] at hh
      omega
    have hs₀ := hs.add hi
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      exact ⟨t,Nat.le_refl _,hs₀,by omega,by rw [ht.dir,ht.west hx];rfl,by omega,ht.col,ht.tape⟩
    rw [ite_eq_right hx]
    by_cases hg : isSeed b x h e = true
    · rw [ite_eq_left hg]
      exact ⟨t,ht.seed (by omega) hg⟩
    rw [ite_eq_right hg]
    let m := shift h (b.testBit (13*(x-1)+(h-1)) == e)
    obtain ⟨hx₁,hy₁⟩ := mid_pos ht (by omega) hh
    change (run s (t+1)).pos.1 = X+x at hx₁
    change weight (run s (t+1)).pos = B+(m:Nat)-1 at hy₁
    have past' : Clean s B (t+1) := fun j hj hx => (hs₀ j (by omega) (by omega)).1
    have hf' := hf.next (by omega) hi.2
    by_cases hm : inBand m = true
    case neg =>
      have he : stop upper q x m = .timeout :=
        Classical.byContradiction fun hn => hm (g hf' hx₁ hy₁ (fun h => (hx h).elim) past' hn)
      rw [ite_eq_left (show (!inBand m) = true by simp [hm]),he]
      trivial
    have hi₁ : B ≤ weight (run s (t+1)).pos ∧ weight (run s (t+1)).pos ≤ B+12 := by
      simp only [inBand,Bool.and_eq_true,decide_eq_true_eq] at hm
      omega
    obtain ⟨hin',hnext⟩ := ht.advance (by omega) hi hi₁
    simp only [hin',Bool.not_true,Bool.false_eq_true,↓reduceIte]
    have hs₁ : Past A s U B (t+1) := fun i hi => hs₀ i (by omega)
    have hs₂ : Past A s U B (t+2) := fun i hi => hs₁.add hi₁ i (by omega)
    exact TraceAt.earlier (ih (hf'.next (by omega) hi₁.2) hs₂ hnext) (by omega)

theorem roll_sound_at (hA : A ≤ X) (g : ExcludesAt upper s X B q) (hs : Past A s U B t)
    (ht : Tracks X B a b x h e (run s t)) (k : Nat) :
    TraceAt A U s X B a t (roll upper q k b x h e) := by
  exact roll_during (u:=t) hA (fun _ => g) ⟨Nat.le_refl _,fun _ _ _ => by omega⟩ hs ht k

theorem roll_sound (hA : A ≤ X) (g : Excludes upper s X B q) (hs : Past A s X B t)
    (ht : Tracks X B a b x h e (run s t)) (k : Nat) :
    Trace A s X B a t (roll upper q k b x h e) := by
  exact roll_sound_at hA (fun hx hy _ => g hx hy) hs ht k

theorem launch_sound (g : Boundary upper s X B q) (hs : Ribbon s X B t)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board b) (k : Nat) :
    Witness s X B a t (launch upper q k b (weight (run s t).pos-B)) := by
  have hp := hs.right (Nat.le_refl _) (by omega)
  unfold launch
  apply roll_sound (A:=X-5) (by omega) (fun hx hy => g.inside hx hy) (fun i hi => hs i (by omega))
  exact ⟨ha,hz,by omega,by omega,hd,by decide⟩

#print axioms launch_sound
end LangtonsAnt.Twelve.Energy.Brink
