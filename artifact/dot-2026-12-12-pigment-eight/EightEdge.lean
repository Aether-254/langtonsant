import EightFlight

/-!
# Orienting a detected midpoint without an axis bit

The wrong orientation is the state one step into exact time
reversal. A trajectory forever east of the gate cannot be this
one: it would have to return to the old head on the other side.
-/
namespace LangtonsAnt.Pigment.Eight
open BoardTrace TimeReversal
set_option maxHeartbeats 0
variable {s t : State} {n : Nat} {a R : Int} {ps : List Point}

def forward (R : Int) (ps : List Point) (m : Point) (a : Int) : Bool :=
  let pose := orient a m
  pursue R ⟨ps,pose.1,pose.2⟩ 103

def either (R : Int) (ps : List Point) (m : Point) : Bool :=
  forward R ps m 0 || forward R ps m 1

def guess (s : State) (a : Int) : State :=
  let p := orient a (middle s)
  ⟨s.board,p.1,p.2⟩

theorem guessed (s : State) : guess s (axisParity s)=s := by
  unfold guess
  rw [orient_middle]

theorem other (s : State) : middle (step (reverseC s))=middle s := by
  rw [step_reverseC]
  cases e : s.dir <;> simp only [middle,e,oppositeC,move] <;>
    apply Prod.ext <;> simp only <;> omega

theorem options (s : State) (bit : a=0 ∨ a=1) :
    guess s a=s ∨ guess s a=step (reverseC s) := by
  have split : a=axisParity s ∨ a=axisParity (step (reverseC s)) := by
    rw [axisParity_step]
    have d := reverseC_axis_ne s
    unfold axisParity at *
    omega
  rcases split with e|e
  · rw [e];exact Or.inl (guessed s)
  right
  have q := guessed (step (reverseC s))
  unfold guess at q
  rw [other] at q
  rw [e]
  have b : (step (reverseC s)).board=s.board := by rw [step_reverseC]
  rw [b] at q
  exact q

def FrontList (R : Int) (b : Board) (ps : List Point) : Prop :=
  ∀ p : Point, R<p.1 → (b p=true ↔ p∈ps)

theorem record (h : FrontList R t.board ps) (a : Int) :
    forward R ps (middle t) a=true ↔ Arrives R (guess t a) 103 := by
  apply pursuit
  refine ⟨rfl,rfl,?_⟩
  intro p k
  apply Bool.eq_iff_iff.mpr
  simp only [guess,FiniteState.toState,decide_eq_true_eq]
  exact h p k

theorem not_back (rel : run s n=t) (old : s.pos.1≤R)
    (far : 2*(R+1)≤(middle t).1) (k : Nat) :
    ¬Arrives R (step (reverseC t)) k := by
  intro a
  have pos : 0<n := by
    by_cases e : n=0
    · rw [e,run_zero] at rel
      rw [←rel] at far
      cases d : s.dir <;> simp only [middle,d,move] at far <;> omega
    omega
  have past : run (reverseC t) n=reverseC s := by
    rw [←rel]
    simpa using run_reverseC_run s 0 n
  have v := a.future (n-1)
  rw [←next,show n-1+1=n by omega,past] at v
  exact Int.not_lt.mpr old v

theorem either_iff (rel : run s n=t) (old : s.pos.1≤R)
    (far : 2*(R+1)≤(middle t).1) (h : FrontList R t.board ps) :
    either R ps (middle t)=true ↔ Arrives R t 103 := by
  rw [either,Bool.or_eq_true,record h,record h]
  have branch (a : Int) (bit : a=0 ∨ a=1) (e : Arrives R (guess t a) 103) :
      Arrives R t 103 := by
    rcases options t bit with g|g
    · rw [g] at e;exact e
    rw [g] at e
    exact (not_back rel old far _ e).elim
  refine ⟨fun a => a.elim (branch 0 (Or.inl rfl)) (branch 1 (Or.inr rfl)),?_⟩
  intro yes
  have ok : Arrives R (guess t (axisParity t)) 103 := by rw [guessed];exact yes
  have a : axisParity t=0 ∨ axisParity t=1 := by unfold axisParity;omega
  rcases a with e|e
  · rw [e] at ok;exact Or.inl ok
  rw [e] at ok;exact Or.inr ok

#print axioms options
#print axioms record
#print axioms not_back
#print axioms either_iff
end LangtonsAnt.Pigment.Eight
