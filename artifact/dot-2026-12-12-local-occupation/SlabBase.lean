import PressureRows

/-!
# Local budgets on one side of a cut

A slab consists of the H rows starting at Y. There is no constraint
above or below it. Sides are measured by a count of queries, not by a
worst-case condition on the initial board.
-/

namespace LangtonsAnt.Mouth.Local
open DiagonalStrip (visitTimes)
open StripRow (view)
noncomputable section
open scoped Classical

def zone (Y : Int) (H : Nat) (p : Point) : Prop := Y≤p.2 ∧ p.2<Y+H

def beyond (X : Int) (W : Nat) (p : Point) : Prop :=
  p.1<X ∨ X+W≤p.1

def slab (Y : Int) (H : Nat) := tally (zone Y H)

def leaks (X Y : Int) (W H : Nat) :=
  tally (fun p => zone Y H p ∧ beyond X W p)

variable {X Y : Int} {s : State} {n W H d : Nat}

theorem slab_mono (Y : Int) (s : State) (n : Nat) (h : d≤H) :
    slab Y d s n ≤ slab Y H s n :=
  tally_mono (by intro p; unfold zone; omega) s n

theorem slab_le (Y : Int) (H : Nat) (s : State) (n : Nat) :
    slab Y H s n ≤ upper Y s n :=
  tally_mono (by intro p h; exact h.1) s n

theorem leaks_mono (X Y : Int) (W : Nat) (s : State) (n : Nat) (h : d≤H) :
    leaks X Y W d s n ≤ leaks X Y W H s n :=
  tally_mono (by intro p; unfold zone beyond; omega) s n

theorem slab_mirror (Y : Int) (H : Nat) (s : State) (n : Nat) :
    slab Y H (view false false s) n = slab Y H s n := by
  unfold slab
  rw [tally_mirror]
  rfl

theorem leaks_mirror (X Y : Int) (W H : Nat) (s : State) (n : Nat) :
    leaks (1-X-W) Y W H (view false false s) n = leaks X Y W H s n := by
  unfold leaks
  rw [tally_mirror]
  apply congrArg (fun f => tally f s n)
  funext p
  apply propext
  simp only [beyond,zone]
  omega

theorem five_difference (X Y : Int) (H : Nat) (s : State) (n : Nat) :
    StripFive.Leak.above X Y s n =
      StripFive.Leak.above X (Y+H) s n + leaks X Y 5 H s n := by
  unfold StripFive.Leak.above leaks
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [StripFive.Leak.debit,StripFive.Leak.debit,tally_step,ih]
    split <;> split <;> split <;>
      simp only [zone,beyond,StripFive.Leak.inside,decide_eq_true_eq] at * <;> omega

theorem column_succ (x y : Int) (r : Nat) (s : State) (n : Nat) :
    tally (column x y (r+1)) s n =
      tally (column x y r) s n + (visitTimes s (x,y+r) n).length := by
  rw [visits_eq]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tally_step,tally_step,tally_step,ih]
    split <;> split <;> split <;> simp only [column,Prod.ext_iff] at * <;> omega

theorem light (s : State) (n : Nat) {p : Point} (hd : 0<d) (hy : Y≤p.2)
    (hh : p.2+d≤Y+H) :
    ∃ i : Nat, i<d ∧ d*(visitTimes s (p.1,p.2+i) n).length ≤ slab Y H s n := by
  apply Classical.byContradiction
  intro h
  have ht (r : Nat) (hr : r≤d) :
      r * (slab Y H s n + 1) ≤ d * tally (column p.1 p.2 r) s n := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hi := ih (by omega)
      have he : slab Y H s n < d*(visitTimes s (p.1,p.2+r) n).length :=
        Nat.lt_of_not_le (fun hl => h ⟨r,by omega,hl⟩)
      rw [Nat.succ_mul,column_succ,Nat.mul_add d]
      omega
  have h₀ := Nat.le_of_mul_le_mul_left (ht d (Nat.le_refl _)) hd
  have h₁ : tally (column p.1 p.2 d) s n ≤ slab Y H s n :=
    tally_mono (by intro q; unfold column zone; omega) s n
  omega

end
end LangtonsAnt.Mouth.Local
