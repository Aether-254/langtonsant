import TideSlack

/-!
# Uniform overhead, and the relative height of each prefix cylinder

Uniformity on arbitrary-board physical prefixes is equivalent to
the same overhead on the limiting thresholds of finite-price
tapes. Zero overhead recovers the conjecture. The one-unit
formulation concerns limit points, not standardness of the limits.
-/
namespace LangtonsAnt.Pigment.Tide
open Strata Chronicle
set_option maxHeartbeats 800000
variable {x : Stream} {n c d k w : Nat}

def Uniform (w : Nat) := ∀ x, Physical x → ∀ n, mu x n≤price x n+w

theorem uniform_iff (w : Nat) :
    Uniform w ↔ ∀ d x, Minimal d x → crest x≤d+w := by
  constructor
  · intro a d x h
    apply (supremum h).mpr
    intro n
    exact Nat.le_trans (a x (physical h.1) n)
      (Nat.add_le_add_right (by_prefix.mp h.1 n).realize.2.1 w)
  intro h x a n
  have p : Near (trace (board x n)) x n := physical_iff.mp a n
  obtain ⟨d,b,m⟩ := cheapest (x:=trace (board x n)) (C:=price x n)
    ⟨_,Nat.le_refl _,rfl⟩
  rw [←near_mu p]
  exact Nat.le_trans ((supremum m).mp (h d _ m) n) (Nat.add_le_add_right b w)

theorem three : Uniform 3 := fun _ a n => (bounds a n).2

theorem zero : Uniform 0 ↔ HighwayConjecture := by
  rw [no_gap]
  exact ⟨fun h _ a n => Nat.le_antisymm (h _ a n) (bounds a n).1,
    fun h _ a n => Nat.le_of_eq (h _ a n)⟩

theorem one :
    Uniform 1 ↔ ∀ c, derive (Good (Cap (c+1)))=Cap c := by
  rw [uniform_iff]
  constructor
  · intro a c
    funext y
    apply propext
    constructor
    · intro t
      have z := Buoy.mono_derive (A:=Good (Cap (c+1))) (B:=Cap (c+1))
        (fun _ h => h.1) _ t
      rwa [derivative] at z
    intro h
    obtain ⟨d,b,m⟩ := cheapest h
    exact (first m).mpr ⟨Nat.le_trans (a d _ m) (Nat.add_le_add_right b 1),
      Nat.add_le_add_right b 1⟩
  intro t d y m
  have v : Level y 0 (d+1) := by
    change derive (Good (Cap (d+1))) y
    rw [t]
    exact m.1
  exact ((first m).mp v).1

theorem through (a : peel k (Good (Cap c)) x) : Cap c x := by
  induction k generalizing x with
  | zero => exact a.1
  | succ i ih =>
    rw [←show closure (Cap c)=Cap c from closed _]
    intro n
    obtain ⟨y,h,p,_⟩ := a n
    exact ⟨y,ih h,p⟩

theorem survival (a : Physical x) (n c k : Nat) :
    (∃ y, Good (peel k (restrict (Good (Cap c)) x n)) y) ↔ mu x n+k≤c := by
  rw [restrict_peel]
  constructor
  · rintro ⟨y,⟨u,p⟩,b⟩
    obtain ⟨d,_,m⟩ := cheapest (through u)
    have v := (Buoy.ambient_iff ⟨m,b⟩).mp u
    have z := (minimal a).mp ⟨y,⟨m,b⟩,p⟩
    omega
  intro b
  obtain ⟨y,m,p⟩ := attained a n
  exact ⟨y,⟨(Buoy.ambient_iff m).mpr b,p⟩,m.2⟩

theorem layer_restrict (k : Nat) (A : Family) (x : Stream) (n : Nat) :
    Buoy.layer k (restrict A x n)=restrict (Buoy.layer k A) x n := by
  have dist (B : Family) : Good (restrict B x n)=restrict (Good B) x n := by
    funext y
    apply propext
    exact ⟨fun ⟨⟨a,p⟩,u⟩ => ⟨⟨a,u⟩,p⟩,fun ⟨⟨a,u⟩,p⟩ => ⟨⟨a,p⟩,u⟩⟩
  induction k with
  | zero => exact dist A
  | succ i ih => rw [Buoy.layer,ih,localize,dist,Buoy.layer]

theorem relative (a : Physical x) (n c k : Nat) :
    (∃ y, Buoy.layer k (restrict (Cap c) x n) y) ↔ mu x n+k≤c := by
  rw [layer_restrict]
  constructor
  · rintro ⟨y,u,p⟩
    have b := Buoy.retained _ _ _ u
    obtain ⟨d,_,m⟩ := cheapest (through b.1)
    have v := (Buoy.relative_iff ⟨m,b.2⟩).mp u
    have z := (minimal a).mp ⟨y,⟨m,b.2⟩,p⟩
    omega
  intro b
  obtain ⟨y,m,p⟩ := attained a n
  exact ⟨y,(Buoy.relative_iff m).mpr b,p⟩

#print axioms uniform_iff
#print axioms three
#print axioms zero
#print axioms one
#print axioms through
#print axioms survival
#print axioms layer_restrict
#print axioms relative
end LangtonsAnt.Pigment.Tide
