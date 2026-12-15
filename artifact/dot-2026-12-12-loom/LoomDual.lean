import LoomTriple
import LoomRails

/-!
# Exact active cost and the dual-rail equality restriction
-/
namespace LangtonsAnt.Pigment.Loom
open Calyx Ledger
set_option maxHeartbeats 500000
variable {xs ys zs : List Bool} {C : Nat}

theorem exact_count (a : xs.length=ys.length) (b : ys.length=zs.length) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧ f.pos=(0,0) ∧
      f.dir=.north ∧ tape f.toState (24*xs.length+32)=triple xs ys zs) ↔
    Quilt.Fits xs ys ∧ Quilt.Fits ys zs ∧ 12*xs.length+16≤C := by
  rw [←Gloss.exact_count]
  obtain ⟨l,_⟩ := full_size a b
  constructor
  · intro t
    obtain ⟨u,d⟩ := Gloss.sound t
    have h := (order a b).mp (by
      unfold Real;rw [l];exact Prism.tree_iff.mpr ⟨_,u⟩)
    change Prism.dark (triple xs ys zs)≤C at d
    rw [(price h.1 h.2).2] at d
    exact ⟨h.1,h.2,d⟩
  rintro ⟨x,y,v⟩
  have r := (order a b).mpr ⟨x,y⟩
  unfold Real at r
  rw [l] at r
  refine Gloss.at_most.mpr ⟨Ledger.model _,?_,(Gloss.sound r).1⟩
  change Prism.dark (triple xs ys zs)≤C
  rwa [(price x y).2]

theorem equal_rails (a : xs.length=ys.length) (b : ys.length=zs.length) :
    Real (triple (dual xs) (dual ys) (dual zs)) ↔ xs=ys ∧ ys=zs := by
  rw [order (by simp [dual_size,a]) (by simp [dual_size,b]),dual_order,dual_order]

theorem exact_rails (a : xs.length=ys.length) (b : ys.length=zs.length) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧ f.pos=(0,0) ∧
      f.dir=.north ∧ tape f.toState (48*xs.length+32)=triple (dual xs) (dual ys) (dual zs)) ↔
    xs=ys ∧ ys=zs ∧ 24*xs.length+16≤C := by
  have h := exact_count (C:=C) (xs:=dual xs) (ys:=dual ys) (zs:=dual zs)
    (by simp [dual_size,a]) (by simp [dual_size,b])
  rw [dual_order,dual_order,dual_size,←Nat.mul_assoc,←Nat.mul_assoc] at h
  exact h

#print axioms exact_count
#print axioms equal_rails
#print axioms exact_rails
end LangtonsAnt.Pigment.Loom
