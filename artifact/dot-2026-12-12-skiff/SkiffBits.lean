import SluiceSummary
import LumenHole

/-!
# Three counts outside both earlier tests

The histogram is measured on the original trajectory. Only the
center and its two neighbors farther west are tested.
-/
namespace LangtonsAnt.Pigment.Skiff
open Inlet Sluice
set_option maxHeartbeats 840000
variable {s : State} {n : Nat} {i : Int}

def Need (q : Int → Nat) := q 2=3 ∧ q 3=1 ∧ q 4≤2

theorem disjoint {q : Int → Nat} (h : Need q) : ¬Open q := by
  rcases h with ⟨x,y,_⟩
  rintro (z|⟨_,w,_⟩)
  · omega
  rcases w with ⟨z,_⟩|z <;> omega

theorem upper (e : Fresh s n) (v : i≠1) :
    bit s (A i) (n+3)=upperHits s n i := by
  have a : (run s (n+1)).pos≠A i := by
    rw [e.back_two.1]
    intro h
    simp only [A,Prod.mk.injEq] at h
    omega
  have b : (run s (n+2)).pos≠A i := by
    rw [e.back_one.1]
    intro h
    simp only [A,Prod.mk.injEq] at h
    omega
  rw [(untouched b).2,(untouched a).2,upperHits,Acount e.toArrival (Nat.le_refl _)]

theorem arithmetic (e : Fresh s n) :
    Need (histogram s n) ↔ bit s (A 2) (n+3)=0 ∧ bit s (A 3) (n+3)=1 ∧
      bit s (A 4) (n+3)=0 ∧ bit s (Q 3) (n+3)=1 := by
  rw [Need,upper e (by decide : (2:Int)≠1),upper e (by decide : (3:Int)≠1),
    upper e (by decide : (4:Int)≠1)]
  have h := e.three
  have b := e.off (by decide : (3:Int)≠2)
  have u := e.off (by decide : (4:Int)≠2)
  have v := bit_bound s (Q 3) (n+3)
  have w := bit_bound s (Q 4) (n+3)
  rw [show (3-1:Int)=2 by rfl] at b
  rw [show (4-1:Int)=3 by rfl] at u
  unfold histogram upperHits
  omega

def Rear (b : Board) :=
  b (-2,0)=false ∧ b (-3,1)=true ∧ b (-4,2)=false ∧ b (-3,0)=true ∧
  b (-2,-1)=true ∧ b (0,-1)=false ∧ b (-1,-1)=false ∧ b (-1,0)=true ∧
  b (-2,1)=false ∧ b (-3,2)=false ∧ b (-4,3)=false

theorem white {p : Point} : bit s p n=0 ↔ (run s n).board p=false := by
  unfold bit
  cases (run s n).board p <;> decide

theorem black {p : Point} : bit s p n=1 ↔ (run s n).board p=true := by
  unfold bit
  cases (run s n).board p <;> decide

theorem colors (e : Fresh s n) : Need (histogram s n) ↔ Rear (run s (n+3)).board := by
  constructor
  · intro h
    have p := (central_bit e).mpr (by have z := h.1;omega)
    obtain ⟨w,x,y⟩ := e.automatic
    obtain ⟨a,b,c,d⟩ := (arithmetic e).mp h
    exact ⟨white.mp a,black.mp b,white.mp c,black.mp d,p,w,x,y,
      Lumen.first_lane e.toArrival (by decide) (by decide),
      Lumen.first_lane e.toArrival (by decide) (by decide),
      Lumen.first_lane e.toArrival (by decide) (by decide)⟩
  rintro ⟨a,b,c,d,_⟩
  apply (arithmetic e).mpr
  exact ⟨white.mpr a,black.mpr b,white.mpr c,black.mpr d⟩

#print axioms disjoint
#print axioms upper
#print axioms arithmetic
#print axioms colors
end LangtonsAnt.Pigment.Skiff
