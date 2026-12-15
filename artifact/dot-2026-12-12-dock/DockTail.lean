import DockPhase

/-!
# Reduction of infinite forward protection to a finite test

After the residual block the live set is SeedLive 2 (−2).
Its minimum x is 2 and maximum y is 1. Its projection extends
without bound toward positive x and negative y.
-/
namespace LangtonsAnt.Pigment.Dock
open Fourteen Dial Fuse
set_option maxHeartbeats 750000
variable {p : Point} {d : Direction} {i : Fin 104}

def Facing (d : Direction) (p : Point) :=
  (d=.east ∧ p.1≤2) ∨ (d=.south ∧ 1≤p.2)

def Guard (i : Fin 104) :=
  Facing (dir i) (point i) ∧
    ∀ j : Fin 104, i.val≤j.val → along (dir i) (point i)≤along (dir i) (point j)

instance (i : Fin 104) : Decidable (Guard i) := by
  unfold Guard Facing
  infer_instance

theorem ray (x : Int) (h : 2≤x) : SeedLive 2 (-2) (x,-2-x) := by
  have t : weight (x,-2-x)= -2 := by unfold weight;simp;omega
  rw [SeedLive,t]
  exact ⟨h,by decide,by decide,Nat.zero_le _⟩

theorem ceiling : SeedLive 2 (-2) (3,1) := by
  unfold SeedLive
  decide

theorem rise {j : Nat} (u : j≤10) : j≤seedStart j+5 := by
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem limit (h : SeedLive 2 (-2) p) : 2≤p.1 ∧ p.2≤1 := by
  obtain ⟨x,b,t,u⟩ := h
  have y := rise (j:=(weight p-(-2)).toNat) (by omega)
  unfold weight at y u
  omega

theorem tail_iff :
    (∀ q, SeedLive 2 (-2) q → along d p≤along d q) ↔ Facing d p := by
  constructor
  · intro h
    have a := h _ (ray 2 (by decide))
    have b := h _ ceiling
    cases d with
    | north =>
      have c := h _ (ray (2+p.2.natAbs) (by omega))
      change p.2≤ -2-(2+(p.2.natAbs:Int)) at c
      omega
    | east => exact .inl ⟨rfl,a⟩
    | south =>
      change -p.2≤ -1 at b
      exact .inr ⟨rfl,by omega⟩
    | west =>
      have e := h _ (ray (2+p.1.natAbs) (by omega))
      change -p.1≤ -(2+(p.1.natAbs:Int)) at e
      omega
  intro h q m
  have z := limit m
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact Int.le_trans e z.1
  change -p.2≤ -q.2
  omega

theorem finite : Docked i ↔ Guard i := by
  constructor
  · intro h
    exact ⟨tail_iff.mp (fun q t => h q (.inr t)),fun j e => h _ (.inl ⟨j,e,rfl⟩)⟩
  intro h p m
  rcases m with ⟨j,e,rfl⟩|q
  · exact h.2 _ e
  exact tail_iff.mpr h.1 _ q

#print axioms ray
#print axioms ceiling
#print axioms limit
#print axioms tail_iff
#print axioms finite
end LangtonsAnt.Pigment.Dock
