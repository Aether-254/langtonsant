import HarborVerified
import SkiffCofinal

/-!
# Four counts, with no condition on an infinite ray

A histogram belongs to the original orbit, strictly before the
first arrival. Each trigger uses the same histogram.
-/
namespace LangtonsAnt.Pigment.Tiller
open Palette Sluice
open Inlet (Record)
set_option maxHeartbeats 840000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t n : Nat}
  {q : Int → Nat}

def Clear (q : Int → Nat) :=
  q 1≤2 ∧ ((q 2≠3 ∧ q 3≤2) ∨ q 3=0)
def Pass (q : Int → Nat) := q 2=5 ∨ Clear q ∨ Skiff.Need q
def Locked (q : Int → Nat) :=
  (q 2=2 ∧ (3≤q 1 ∨ 3≤q 3)) ∨
  (q 2=3 ∧ ((q 3=0 ∧ 3≤q 1) ∨ (q 3=1 ∧ 3≤q 4) ∨ q 3=2))

theorem included (m : Skiff.Pass q) : Pass q := by
  rcases m with (x|⟨x,y,_⟩)|h
  · exact .inl x
  · exact .inr (.inl ⟨x,y⟩)
  exact .inr (.inr h)

theorem low (i : Int) :
    upperHits (normalize r o s) n i=0 ↔
      ¬∃ j, j+2<n+3 ∧ (run s j).pos=Buoy.place r o (A i) := by
  rw [upperHits,show ∀ m : Nat, m=0 ↔ ¬0<m from fun _ => by omega,positive]
  simp only [Inlet.here,show ∀ j : Nat, j+2<n+3 ↔ j<n+1 from fun _ => by omega]

theorem free (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    Clear (profile f.toState t r o) ↔ Harbor.Free f.toState t r o := by
  obtain ⟨m,rfl,h⟩ := fresh z b
  rw [normalized,Clear,h.corner,h.third,low,low]
  rfl

theorem fires (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    Pass (profile f.toState t r o) ↔
      Inlet.Seen f.toState t r o ∨ Harbor.Free f.toState t r o ∨
        Skiff.Running f t r o := by
  have h : Skiff.High f t r o := ⟨z,b⟩
  rw [Pass,(exact_test z b).1,free z b,h.exact_tape]

theorem arithmetic (a : q 2=2 ∨ q 2=3 ∨ q 2=5) (x : q 2=3 → q 3≤2) :
    ¬Pass q ↔ Locked q := by
  rcases a with a|a|a
  · simp [Pass,Clear,Skiff.Need,Locked,a]
    <;> omega
  · have u := x a
    rcases (show q 3=0 ∨ q 3=1 ∨ q 3=2 by omega) with v|v|v <;>
      simp [Pass,Clear,Skiff.Need,Locked,a,v] <;> omega
  simp [Pass,Clear,Skiff.Need,Locked,a]

theorem reject (e : Fresh s n) : ¬Pass (histogram s n) ↔ Locked (histogram s n) := by
  have a : histogram s n 2=2 ∨ histogram s n 2=3 ∨ histogram s n 2=5 := e.list
  have h : histogram s n 2=3 ↔ upperHits s n 2=0 := e.three
  have u : upperHits s n 3≤1 := e.upper 3
  have v := row_sum e (by decide : (3:Int)≠2)
  rw [show (3-1:Int)=2 by rfl] at v
  have x : histogram s n 2=3 → histogram s n 3≤2 := by omega
  exact arithmetic a x

theorem blocked (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    ¬Pass (profile f.toState t r o) ↔ Locked (profile f.toState t r o) := by
  obtain ⟨m,rfl,h⟩ := fresh z b
  rw [normalized,reject h]

#print axioms included
#print axioms low
#print axioms free
#print axioms fires
#print axioms arithmetic
#print axioms reject
#print axioms blocked
end LangtonsAnt.Pigment.Tiller
