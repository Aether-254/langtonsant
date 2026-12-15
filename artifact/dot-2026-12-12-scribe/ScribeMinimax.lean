import ScribeForce
import LedgerConfirm

/-!
# Sharp online mistakes for every history and scoring start

Histories consist of the initial n reads. Scoring starts at any
fixed K≥n. The best uniform number of further errors is exactly C
minus the number of distinct initially black sites already queried
in the history. The lower bound grants the predictor both the
starting pose and the exact count. The upper bound uses neither.
-/
namespace LangtonsAnt.Pigment.Scribe
open Ledger Fuse
set_option maxHeartbeats 0
variable {f : FiniteState} {C K n q : Nat}

def Uniform (f : FiniteState) (C n K q : Nat) :=
  ∃ a : Forecast, Causal a ∧ ∀ g : FiniteState,
    g.black.Nodup → g.black.length=C → Match f g n →
    ∀ k≥K, loss a g.toState k≤loss a g.toState K+q

def TapeOnly (f : FiniteState) (C n K q : Nat) :=
  ∃ b : List Bool → Bool, ∀ g : FiniteState,
    g.black.length≤C → Same g.toState f.toState n →
    ∀ k≥K, loss (fun s t => b (tape s t)) g.toState k≤
      loss (fun s t => b (tape s t)) g.toState K+q

theorem tape_stronger (h : TapeOnly f C n K q) : Uniform f C n K q := by
  obtain ⟨b,t⟩ := h
  refine ⟨fun s k => b (tape s k),?_,fun g _ u w => t g (Nat.le_of_eq u) w.reads⟩
  exact fun _ _ _ _ _ w => congrArg b (tape_eq.mpr w)

theorem minimax (l : n≤K) (u : loss online f.toState n≤C) :
    (Uniform f C n K q ↔ residual C (tape f.toState n)≤q) ∧
    (TapeOnly f C n K q ↔ residual C (tape f.toState n)≤q) := by
  have down : Uniform f C n K q → residual C (tape f.toState n)≤q := by
    rintro ⟨a,b,v⟩
    obtain ⟨g,d,e,w,k,m,h⟩ := reset_late b f l u
    have z := v g d e w k m
    omega
  have up (h : residual C (tape f.toState n)≤q) : TapeOnly f C n K q := by
    refine ⟨guess,?_⟩
    intro g y w k _
    exact Nat.le_trans (after w y l k) (Nat.add_le_add_left h _)
  exact ⟨⟨down,fun m => tape_stronger (up m)⟩,⟨fun m => down (tape_stronger m),up⟩⟩

theorem initial (f : FiniteState) (C K q : Nat) :
    (Uniform f C 0 K q ↔ C≤q) ∧ (TapeOnly f C 0 K q ↔ C≤q) := by
  have y := minimax (f:=f) (q:=q) (Nat.zero_le K) (show loss online f.toState 0≤C from Nat.zero_le _)
  rwa [residual,realized,loss,Nat.sub_zero] at y

theorem exhausted_iff (d : f.black.Nodup) (u : f.black.length≤C) :
    residual C (tape f.toState n)=0 ↔ f.black.length=C ∧ Covered f n := by
  have x := (least f n).2.1
  rw [←show (model (tape f.toState n)).black.length=C ↔ f.black.length=C ∧ Covered f n from
    exhausted d u,residual]
  omega

theorem full_cost (d : f.black.Nodup) :
    loss online f.toState n=f.black.length ↔ Covered f n := by
  have e := exhausted (n:=n) d (Nat.le_refl _)
  rwa [realized,Exhausted,and_iff_right rfl] at e

#print axioms tape_stronger
#print axioms minimax
#print axioms initial
#print axioms exhausted_iff
#print axioms full_cost
end LangtonsAnt.Pigment.Scribe
