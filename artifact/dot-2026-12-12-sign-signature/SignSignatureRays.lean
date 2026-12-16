import SignSignatureSweep

/-!
# Last initial-black query on the translating rays

For each phase in [U,U+P), test one candidate quotient per
initially black site, then check both signed coordinates. The
quotient is exact on every hit, even for a negative component.
-/

namespace LangtonsAnt.SignTrace.Signature
open Oblique.Footprint (ray count)

variable {f : FiniteState} {U P i : Nat} {w : Point}

theorem count_ray (hw : w≠(0,0)) (p : Point) (k : Nat) :
    count w p (ray w p k)=k := by
  have cancel (x y : Int) : x+y-x=y := by omega
  by_cases hx : w.1≠0
  · simp only [count,ray,ite_eq_left hx,cancel,Int.mul_ediv_cancel _ hx,
      Int.toNat_natCast]
  have hy : w.2≠0 := by
    intro hy
    exact hw (Prod.ext (by simp at hx;exact hx) hy)
  simp only [count,ray,ite_eq_right hx,cancel,Int.mul_ediv_cancel _ hy,
    Int.toNat_natCast]

theorem at_ray (h : HighwayFrom f.toState U P w) (hi : U≤i) (k : Nat) :
    (f.run (i+P*k)).pos=ray w (f.run i).pos k := by
  obtain ⟨j,rfl⟩ := Nat.le.dest hi
  have hh := AffineCheck.blocks (AffineCheck.shifted h) j k
  rw [FiniteState.toState_run,←run_add,←run_add] at hh
  rw [←AffineCheck.position,←AffineCheck.position,Nat.add_assoc]
  exact hh

def mark (P : Nat) (w : Point) (i : Nat) (p q : Point) : Nat :=
  let k := count w p q
  if q=ray w p k then i+P*k+1 else 0

theorem mark_le (h : HighwayFrom f.toState U P w) (hp : 0<P) (hi : U≤i)
    (q : Point) (B : Nat) :
    mark P w i (f.run i).pos q≤B ↔
      ∀ k, (f.run (i+P*k)).pos=q → i+P*k<B := by
  constructor
  · rintro hh k rfl
    rw [at_ray h hi k,mark] at hh
    simp only [count_ray (h.drift_ne_zero hp),ite_true] at hh
    exact hh
  intro hh
  unfold mark
  dsimp only
  split
  · rename_i he
    exact hh _ ((at_ray h hi _).trans he.symm)
  exact Nat.zero_le _

def late (f : FiniteState) (U P : Nat) (w : Point) : Nat :=
  sweep FiniteState.step
    (fun i g => highest f.black (mark P w i g.pos)) (f.run U) U P 0

theorem late_le (h : HighwayFrom f.toState U P w) (hp : 0<P) (B : Nat) :
    late f U P w≤B ↔ ∀ j, U≤j → (f.run j).pos∈f.black → j<B := by
  rw [late,sweep_le (next f),and_iff_right (Nat.zero_le _)]
  constructor
  · intro hh j hj hb
    let i := U+(j-U)%P
    let k := (j-U)/P
    have hi : U≤i := Nat.le_add_right _ _
    have il : i<U+P := Nat.add_lt_add_left (Nat.mod_lt _ hp) U
    have hj' : i+P*k=j := by
      unfold i k
      rw [Nat.add_assoc,Nat.mod_add_div]
      omega
    have hm := (highest_le _ _ _).mp (hh i hi il) _ hb
    have he := (mark_le h hp hi _ _).mp hm k (by rw [hj'])
    omega
  intro hh i hi _
  apply (highest_le _ _ _).mpr
  intro q hq
  apply (mark_le h hp hi _ _).mpr
  intro k hk
  exact hh _ (by omega) (hk.symm ▸ hq)

end LangtonsAnt.SignTrace.Signature
