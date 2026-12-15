import GraftExit
import SealBadge

/-!
# A rigid fourteen-mark patch outside a square

Each site is placed by rotating back from the exit frame.
The entire patch lies in the first six exterior Chebyshev shells.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Fourteen Seal
set_option maxHeartbeats 600000
variable {K : Nat} {r : Direction} {Y : Int}
  {u v : Nat × Nat} {p : Point}

def mark (K : Nat) (r : Direction) (Y : Int) (d : Nat × Nat) : Point :=
  rotatePoint (inverseRotation r) (site ((K:Int)+1) Y d)

def extra (K : Nat) (r : Direction) (Y : Int) :=
  dots.map (mark K r Y)

theorem forward (K : Nat) (r : Direction) (Y : Int) (u : Nat × Nat) :
    rotatePoint r (mark K r Y u)=site ((K:Int)+1) Y u :=
  inverse_rotatePoint r _

theorem separate (e : mark K r Y u=mark K r Y v) : u=v := by
  have a := congrArg (rotatePoint r) e
  rw [forward,forward] at a
  rw [←address_site ((K:Int)+1) Y u,a,address_site]

theorem distinct (K : Nat) (r : Direction) (Y : Int) :
    (extra K r Y).Nodup := by
  apply dots_table.2.1.map
  exact fun _ _ n e => n (separate e)

theorem size (K : Nat) (r : Direction) (Y : Int) :
    (extra K r Y).length=14 := by
  rw [extra,List.length_map,dots_table.1]

theorem member : mark K r Y u∈extra K r Y ↔ u∈dots := by
  constructor
  · intro h
    obtain ⟨v,t,e⟩ := List.mem_map.mp h
    exact separate e ▸ t
  exact fun t => List.mem_map.mpr ⟨_,t,rfl⟩

theorem right_of (K : Nat) (r : Direction) (Y : Int) (u : Nat × Nat) :
    (K:Int)<(rotatePoint r (mark K r Y u)).1 := by
  rw [forward]
  simp only [site,seedPoint]
  omega

theorem outside (K : Nat) (r : Direction) (Y : Int) (u : Nat × Nat) :
    K<norm (mark K r Y u) := by
  have h := right_of K r Y u
  rw [←norm_rotate r]
  unfold norm
  omega

theorem offset (h : u∈dots) : u.1+1≤u.2 ∧ u.2≤u.1+5 := by
  simp only [dots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shells (side : Y.natAbs≤K) (h : p∈extra K r Y) :
    K<norm p ∧ norm p≤K+6 := by
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  refine ⟨outside ..,?_⟩
  have a := offset m
  have b := (dots_table.2.2.1 u m).1
  rw [←norm_rotate r,forward]
  simp only [site,seedPoint,norm]
  omega

theorem endpoints (side : Y.natAbs≤K) :
    (∃ p∈extra K r Y, norm p=K+1) ∧ (∃ p∈extra K r Y, norm p=K+6) := by
  refine ⟨⟨mark K r Y (0,1),member.mpr (by decide),?_⟩,
    ⟨mark K r Y (5,9),member.mpr (by decide),?_⟩⟩ <;>
    rw [←norm_rotate r,forward] <;>
    simp only [site,seedPoint,norm] <;> omega

#print axioms separate
#print axioms distinct
#print axioms size
#print axioms member
#print axioms outside
#print axioms shells
#print axioms endpoints
end LangtonsAnt.Pigment.Graft
