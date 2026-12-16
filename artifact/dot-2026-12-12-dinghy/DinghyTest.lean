import SkiffCofinal
import MeltTest

/-!
# A small input that uses the third receiver

The finite antecedent below concerns only the original board,
through its first arrival. No edited run is replayed.
-/
namespace LangtonsAnt.Pigment.Dinghy
open Palette Sluice
set_option maxHeartbeats 780000
variable {f : FiniteState} {i j : Nat} {p : Point}

def source : FiniteState := ⟨[(0,1),(1,1),(1,-1)],(-1,1),.west⟩
def target : Point := (5,1)
def edited := Skiff.edit source .north target
def middle : FiniteState := {source with black:=source.black++[(5,3)]}
def spare : FiniteState := {middle with black:=middle.black++[(-1,6)]}

def visits (f : FiniteState) (p : Point) : Nat → Nat
  | 0 => 0
  | k+1 => visits f p k + if (f.run k).pos=p then 1 else 0

theorem visits_eq (f : FiniteState) (p : Point) (j : Nat) :
    visits f p j=count f.toState p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [visits,ih,count_next,hit,←FiniteState.toState_run]
    rfl

def First (f : FiniteState) (i : Nat) (p : Point) :=
  (f.run i).pos=p ∧ visits f p i=0
instance (f : FiniteState) (i : Nat) (p : Point) : Decidable (First f i p) := by
  unfold First;infer_instance

theorem First.actual (a : First f i p) : Skiff.FirstAt f i p := by
  refine ⟨Lumen.placed a.1,?_⟩
  intro j h e
  have v : 0<count f.toState p i := positive.mpr ⟨j,h,e⟩
  rw [←visits_eq,a.2] at v;omega

def Audit :=
  Melt.low source .north target 112=true ∧
  (source.run 111).pos=(4,1) ∧ (source.run 112).pos=target ∧
  visits source (3,0) 112=3 ∧ visits source (2,1) 112=1 ∧ visits source (1,2) 112=2 ∧
  First source 3 (0,1) ∧ First source 4 (1,1) ∧ First source 28 (1,-1)
instance : Decidable Audit := by unfold Audit;infer_instance

theorem Audit.high (a : Audit) : Skiff.High source 112 .north target :=
  ⟨⟨Lumen.placed a.2.2.1,⟨111,rfl,Lumen.placed a.2.1⟩,Melt.past a.1⟩,by decide⟩

theorem Audit.profile (a : Audit) :
    let q := Sluice.profile source.toState 112 .north target
    q 2=3 ∧ q 3=1 ∧ q 4=2 := by
  obtain ⟨_,_,_,x,y,z,_⟩ := a
  rw [visits_eq] at x y z
  exact ⟨x,y,z⟩

theorem Audit.need (a : Audit) : Skiff.Need (Sluice.profile source.toState 112 .north target) :=
  ⟨a.profile.1,a.profile.2.1,Nat.le_of_eq a.profile.2.2⟩

theorem Audit.used (a : Audit) :
    Skiff.FirstAt source 3 (0,1) ∧ Skiff.FirstAt source 4 (1,1) ∧
      Skiff.FirstAt source 28 (1,-1) :=
  ⟨a.2.2.2.2.2.2.1.actual,a.2.2.2.2.2.2.2.1.actual,a.2.2.2.2.2.2.2.2.actual⟩

#print axioms visits_eq
#print axioms First.actual
#print axioms Audit.high
#print axioms Audit.profile
#print axioms Audit.need
#print axioms Audit.used
end LangtonsAnt.Pigment.Dinghy
