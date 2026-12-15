import GuideModel
import GuideSearch

/-!
# Bounded simultaneous search for the two minima

For any fixed board with a positive clock, the componentwise least
pair of entrance and period is canonical. Thus a larger search budget
can reveal a pair but cannot replace one without a change of board.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0

abbrev Pair := Nat × Nat
abbrev Check := Nat → Nat → FiniteState → Bool

def Valid (s : State) (a : Pair) := 0<a.2 ∧ Clock a.1 a.2 s
def Exists (s : State) := ∃ a, Valid s a
def Earliest (s : State) (a : Pair) :=
  Valid s a ∧ ∀ b, Valid s b → a.1≤b.1 ∧ a.2≤b.2
def Fits (n : Nat) (a : Pair) := a.1≤n ∧ a.2≤n

def Reduced := ∀ s : State, Exists s → ∃ a, Earliest s a
def Accurate (r : Check) := ∀ {t p : Nat}, 0<p → ∀ f : FiniteState,
    r t p f=true ↔ Clock t p f.toState

def scan (r : Check) (n : Nat) (f : FiniteState) : Option Pair := do
  let q ← first (fun j => r n (j+1) f) n
  let t ← first (fun i => r i (q+1) f) (n+1)
  return (t,q+1)

variable {n k : Nat} {f g : FiniteState} {s z : State} {a b : Pair} {r : Check}

theorem unique (h : Earliest s a) (j : Earliest s b) : a=b := by
  have x := h.2 b j.1
  have y := j.2 a h.1
  exact Prod.ext (by omega) (by omega)

theorem same_valid (eq : EqualReads s z) (a : Pair) : Valid s a ↔ Valid z a := by
  unfold Valid
  exact and_congr_right (fun _ => ⟨Clock.invariant _ _ eq,Clock.invariant _ _ (fun k => (eq k).symm)⟩)

theorem same_min (eq : EqualReads s z) (a : Pair) : Earliest s a ↔ Earliest z a := by
  simp only [Earliest,same_valid eq]

theorem scanned (e : Accurate r) (h : scan r n f=some a) :
    Valid f.toState a ∧ Fits n a := by
  unfold scan at h
  cases b : first (fun j => r n (j+1) f) n with
  | none => simp [b] at h
  | some q =>
    cases c : first (fun i => r i (q+1) f) (n+1) with
    | none => simp [b,c] at h
    | some t =>
      simp [b,c] at h
      subst a
      obtain ⟨u,w⟩ := sound c
      exact ⟨⟨Nat.succ_pos _,(e (Nat.succ_pos _) f).mp w⟩,Nat.le_of_lt_succ u,(sound b).1⟩

theorem discover (e : Accurate r) (h : Earliest f.toState a) (u : Fits n a) :
    scan r n f=some a := by
  obtain ⟨t,_|q⟩ := a
  · exact (Nat.not_lt_zero _ h.1.1).elim
  obtain ⟨⟨_,v,w⟩,leastPair⟩ := h
  change t≤n ∧ q+1≤n at u
  change HighwayFrom f.toState t (q+1) v at w
  have p : first (fun j => r n (j+1) f) n=some q := by
    apply Guide.least u.2
    · exact (e (Nat.succ_pos _) _).mpr ⟨v,fun i l => w i (Nat.le_trans u.1 l)⟩
    intro j m
    exact Nat.le_of_succ_le_succ
      (leastPair (n,j+1) ⟨Nat.succ_pos _,(e (Nat.succ_pos _) f).mp m⟩).2
  have a : first (fun i => r i (q+1) f) (n+1)=some t := by
    apply Guide.least (Nat.lt_succ_of_le u.1)
    · exact (e (Nat.succ_pos _) _).mpr ⟨v,w⟩
    intro i m
    exact (leastPair (i,q+1) ⟨Nat.succ_pos _,(e (Nat.succ_pos _) f).mp m⟩).1
  simp [scan,p,a]

theorem found (e : Accurate r) (m : Reduced) :
    scan r n f=some a ↔ Earliest f.toState a ∧ Fits n a := by
  constructor
  · intro h
    obtain ⟨p,u⟩ := scanned e h
    obtain ⟨b,z⟩ := m _ ⟨a,p⟩
    obtain ⟨i,j⟩ := z.2 a p
    have y := discover e z (n:=n) ⟨Nat.le_trans i u.1,Nat.le_trans j u.2⟩
    rw [Option.some.inj (h.symm.trans y)]
    exact ⟨z,Nat.le_trans i u.1,Nat.le_trans j u.2⟩
  exact fun h => discover e h.1 h.2

theorem persists (e : Accurate r) (m : Reduced) (l : n≤k)
    (v : g.toState=f.toState) (h : scan r n f=some a) : scan r k g=some a := by
  obtain ⟨x,u⟩ := (found e m).mp h
  exact discover e (by rwa [v]) ⟨Nat.le_trans u.1 l,Nat.le_trans u.2 l⟩

#print axioms same_min
#print axioms scanned
#print axioms discover
#print axioms found
#print axioms persists
end LangtonsAnt.Pigment.Guide
