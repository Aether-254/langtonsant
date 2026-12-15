import BasinBoxes
import RippleClasses

/-!
# Late first visits inject into drift columns

For any positive eastward drift component d, label a point by its
column modulo d and the integer determinant against the displacement.
Both labels are exact invariants under the full displacement. Within
one actual column, distinct heights have distinct second labels.
-/
namespace LangtonsAnt.Basin
open Ripple.Fibre

def phaseLabel (v p : Point) : Point := (p.1%v.1,v.1*p.2-v.2*p.1)

def labels (s : State) (P : Nat) (v : Point) :=
  (rankZeroReps P (readColor s)).map fun i => phaseLabel v (run s i).pos

variable {s : State} {P N t : Nat} {X Y : Int} {v : Point}

theorem invariant (v p : Point) :
    phaseLabel v (p.1+v.1,p.2+v.2)=phaseLabel v p := by
  have h₁ : (p.1+v.1)%v.1=p.1%v.1 := by simp
  simp only [phaseLabel,h₁,Int.mul_add,Int.mul_comm v.1 v.2]
  exact Prod.ext rfl (by dsimp; omega)

theorem distinct (hv : 0<v.1) (X : Int) (ys : List Int) (hn : ys.Nodup) :
    (ys.map fun y => v.1*y-v.2*X).Nodup := by
  apply List.pairwise_map.mpr
  apply hn.imp
  intro y z h eq
  exact h (Int.eq_of_mul_eq_mul_left (by omega : v.1≠0) (by omega))

theorem shift_label (h : HighwayFrom s 0 P v) (k i : Nat) :
    phaseLabel v (run s (P*k+i)).pos=phaseLabel v (run s i).pos := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show P*k+P+i=P*k+i+P by omega,(h _ (Nat.zero_le _)).1,invariant,ih]

theorem represented (h : HighwayFrom s 0 P v) (hp : 0<P) (ht : 2*P*P≤t)
    (hf : Fresh s t) : phaseLabel v (run s t).pos∈labels s P v := by
  have hk := (Nat.le_div_iff_mul_le hp).mpr ht
  have hj := Nat.mod_lt t hp
  have ht' := Nat.div_add_mod t P
  have hr := (block_fresh h hp hk hj).mp (by rwa [ht'])
  exact List.mem_map.mpr ⟨_,mem_rankZeroReps.mpr ⟨hj,hr⟩,
    by simpa only [ht'] using (shift_label h (t/P) (t%P)).symm⟩

theorem first_at (h : HighwayFrom s 0 P v) (hp : 0<P)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X)
    (hy : Hit s N X Y) : phaseLabel v (X,Y)∈labels s P v := by
  obtain ⟨i,_,hi⟩ := hy
  obtain ⟨j,hj,hf⟩ := exists_first_nat (fun t => (run s t).pos=(X,Y)) ⟨i,hi⟩
  have ht : 2*P*P≤j := by
    apply Nat.le_of_not_lt; intro hk
    have hh := hg j hk
    rw [hj] at hh; exact (Int.lt_irrefl _ hh)
  have hw : Fresh s j := fun t ht he => hf t ht (he.trans hj)
  rw [←hj]
  exact represented h hp ht hw

end LangtonsAnt.Basin
