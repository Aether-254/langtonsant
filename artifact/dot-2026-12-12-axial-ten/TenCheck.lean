import TenFlow

/-!
# Projecting certificates for an axial strip

A row records a seam, the concrete suffix to its right and symbolic
sets of seam colors. To the left of the seam both motion and board
colors are free. When moving the seam right we discard that part of
the configuration *only* after checking an explicit target row.

Fuel and target indices are untrusted hints. A successful branch
either hits a transverse wall or proves coverage at the target seam.
-/

namespace LangtonsAnt.AxialTen

structure Table where
  width : Nat
  count : Nat
  row : Nat → Row

/-- `x` is relative to the old seam `L`. A projected color is obtained
from the concrete suffix. With the same seam, the entire symbolic set
must fit at the target. -/
def Table.land (T : Table) (L C j b x y : Nat) (e : Bool) : Bool :=
  let R := T.row j
  decide (j<T.count) && decide (L+x≤R.seam) &&
    if R.seam=L then
      b == R.right && inside C (R.source y e)
    else
      let v := b >>> (10*(R.seam-L-1))
      let S := if L+x<R.seam then R.west else R.source y e
      v >>> 10 == R.right && S.testBit (v%1024)

/-- One unit of fuel takes two actual steps (vertical, then horizontal),
unless the vertical step encounters a transverse wall. -/
def Table.play (T : Table) (L C j : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, b,x,y,e => T.land L C j b x y e
  | f+1,b,x,y,e =>
    if x=0 ∨ T.width≤L+x then false else
      let a := 10*(x-1)
      let i := a+y
      let u := b.testBit i == e
      if (y=0 ∧ u=false) ∨ (y=9 ∧ u=true) then true else
        let m := if u then y+1 else y-1
        let k := a+m
        let b' := b ^^^ 2^i
        let r := b'.testBit k != u
        T.play L C j f (b' ^^^ 2^k) (if r then x+1 else x-1) m r

def Table.port (T : Table) (R : Row) (m : Nat) : Bool :=
  let C := R.flow m true
  inside (R.flow m false) R.west &&
    (C == 0 || T.play R.seam C (R.link m) (R.fuel m) R.right 1 m true)

def Table.valid (T : Table) (i : Nat) : Bool :=
  let R := T.row i
  decide (R.seam<T.width) &&
    [0,1,2,3,4].all fun k => T.port R (2*k+(1-R.seam%2))

def Table.start (T : Table) : Bool :=
  let R := T.row 0
  decide (0<T.count) && R.right == 0 && R.west.testBit 0

def Table.Checked (T : Table) : Prop :=
  T.start = true ∧ AxialNine.Span T.valid 0 T.count

variable {T : Table} {i m : Nat}

theorem Table.Checked.seam_lt (h : T.Checked) (hi : i<T.count) :
    (T.row i).seam < T.width := by
  have hv := h.2 i (by omega) hi
  simp only [Table.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1

theorem Table.Checked.port (h : T.Checked) (hi : i<T.count)
    (hm : m<10) (hp : m%2≠(T.row i).seam%2) : T.port (T.row i) m = true := by
  have hv := h.2 i (by omega) hi
  simp only [Table.valid,Bool.and_eq_true,List.all_eq_true] at hv
  have hk : m/2 ∈ ([0,1,2,3,4] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ht := hv.2 _ hk
  rw [show 2*(m/2)+(1-(T.row i).seam%2)=m by omega] at ht
  exact ht

end LangtonsAnt.AxialTen
