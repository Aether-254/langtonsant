import FoldColumn

/-!
# Column dynamics and vertical winding

Success at displacement (m,d) is preserved by the one-column map.
After m iterations the normalized list returns, while the sum of the
m changes of height is exactly d. No least-period or primitivity
assumption is used, and no converse from a bare cycle is asserted.
-/

namespace LangtonsAnt.FreshPieces.Fold
open DiagonalStrip EastExcursionReplay

def climb (P : Nat) (l : List Int) : Nat → List Int
  | 0 => l
  | n+1 => advance P (climb P l n)

def winding (P : Nat) (l : List Int) : Nat → Int
  | 0 => 0
  | n+1 => winding P l n+rise P (climb P l n)

variable {s : State} {v : Point} {T P k : Nat} {X Y : Int} {l : List Int}

theorem Panel.right (h : Panel s T P v X) (n : Nat) : Panel s T P v (X+n) :=
  ⟨h.shift,h.advance,h.period,h.far.mono (by omega)⟩

theorem Panel.emit_climb (h : Panel s T P v X)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (hc : Emits s X (Y,l)) (n : Nat) :
    Emits s (X+n) (Y+winding P l n,climb P l n) := by
  induction n with
  | zero => simpa only [Int.natCast_zero,Int.add_zero,winding,climb] using hc
  | succ n ih =>
    have hh := ((h.right n).successor (fun p hp => hw p (by omega)) ih).2
    rw [Int.natCast_succ,←Int.add_assoc,winding,climb,←Int.add_assoc Y]
    exact hh

private theorem rebuild_white (P : Nat) (B : Board) (y : Int) (l : List Int)
    (p : Point) (hx : (P:Int)≤p.1) (hb : B p=false) :
    (rebuild P (launch B y) l).board p=false := by
  induction l generalizing y B with
  | nil => exact hb
  | cons z l ih =>
    rw [rebuild]
    apply ih
    obtain ⟨t,ht,he,_⟩ := returned_run P (launch B y)
    have hw (j : Nat) (_ : 0≤j) (hj : j<t) : (run (launch B y) j).pos.1<(P:Int) := by
      have hh := x_le_xstart_add_time (launch B y) j
      change (run (launch B y) j).pos.1≤0+(j:Int) at hh
      omega
    rw [he,eastern_board_fixed (Nat.zero_le t) hw hx,run_zero]
    exact hb

theorem seed_white (P : Nat) (l : List Int) (p : Point) (hx : (P:Int)≤p.1) :
    (seed P l).board p=false := rebuild_white P _ _ _ p hx rfl

theorem test_emits (ht : test v P l=true) (hk : (P:Int)≤(k:Int)*v.1) :
    Emits (seed P l) ((k:Int)*v.1) ((k:Int)*v.2,l) :=
  ⟨P*k,fun _ hn => test_recurs ht hk hn⟩

theorem test_emits_climb (ht : test v P l=true) (hk : (P:Int)<(k:Int)*v.1) (n : Nat) :
    Emits (seed P l) ((k:Int)*v.1+n) ((k:Int)*v.2+winding P l n,climb P l n) :=
  (test_panel ht hk).emit_climb (fun p hp => seed_white _ _ p (by omega))
    (test_emits ht (Int.le_of_lt hk)) n

private theorem first_deep (ht : test v P l=true) : (P:Int)<((P+1:Nat):Int)*v.1 := by
  have hh := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from (test_positive ht).1)
    (Int.natCast_nonneg (P+1))
  rw [Int.mul_one] at hh
  omega

theorem test_climb (ht : test v P l=true) (n : Nat) :
    test v P (climb P l n)=true ∧ output P (climb P l n)≠[] := by
  have hd := first_deep ht
  have hc := test_emits_climb ht hd n
  have hp := (test_panel ht hd).right n
  have hw (p : Point) (hx : ((P+1:Nat):Int)*v.1+n≤p.1) : (seed P l).board p=false :=
    seed_white P l p (by omega)
  exact ⟨hp.emits_test hw hc,(hp.successor hw hc).1⟩

theorem test_advance (ht : test v P l=true) : test v P (advance P l)=true :=
  (test_climb ht 1).1

/-- Exactly m advances return the original signature with displacement
d. This also covers a period that is a multiple of a shorter one. -/
theorem test_winding (ht : test v P l=true) :
    climb P l v.1.toNat=l ∧ winding P l v.1.toNat=v.2 := by
  have hm := (test_positive ht).1
  have hd := first_deep ht
  have hc := test_emits_climb ht hd v.1.toNat
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hc
  have he : (P:Int)<((P+1+1:Nat):Int)*v.1 := by
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega
  have hc' := test_emits ht (Int.le_of_lt he)
  rw [Int.natCast_succ,Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul] at hc'
  have hu := hc.unique hc'
  rw [Prod.mk.injEq] at hu
  exact ⟨hu.2,by omega⟩

#print axioms seed_white
#print axioms test_emits_climb
#print axioms test_climb
#print axioms test_advance
#print axioms test_winding

end LangtonsAnt.FreshPieces.Fold
