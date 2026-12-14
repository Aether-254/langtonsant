import FoldDelay

/-!
# Exact time cocycle along the column orbit

For each positive n the cumulative delay is precisely the time of
the last east arrival into x=n on the original seed. Its translated
continuation is the seed of the n-th normalized list. At n=m this
recovers exactly P, including for a nonleast period.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def elapsed (P : Nat) (l : List Int) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed P l n + delay P (climb P l n)

variable {s u : State} {v w : Point} {P n i j e t : Nat} {X : Int} {l : List Int}

theorem elapsed_add (P : Nat) (l : List Int) (i j : Nat) :
    elapsed P l (i+j)=elapsed P l i+elapsed P (climb P l i) j := by
  induction j with
  | zero => rw [Nat.add_zero,elapsed.eq_1,Nat.add_zero]
  | succ j ih => rw [←Nat.add_assoc,elapsed,ih,climb_add,Nat.add_assoc];rfl

theorem Reference.last_shift (h : Reference s t w u) (hl : LastEastCrossing u X e) :
    LastEastCrossing s (X+w.1) (t+e) := by
  have hx (n : Nat) : (run s (t+n)).pos.1=(run u n).pos.1+w.1 :=
    congrArg Prod.fst (h n).1.1
  obtain ⟨⟨hw,he⟩,hs⟩ := hl
  unfold LastEastCrossing Crossing East at *
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hx];omega
  · rw [Nat.add_assoc,hx];omega
  · intro j hj
    have hu := hs (j-t) (by omega)
    have he' := hx (j-t)
    rw [show t+(j-t)=j by omega] at he'
    omega

theorem test_elapsed_reference (ht : test v P l=true) (n : Nat) :
    Reference (seed P l) (elapsed P l n) (n,winding P l n) (seed P (climb P l n)) := by
  induction n with
  | zero => rw [Int.natCast_zero];exact .refl _
  | succ n ih =>
    have hh := (test_delay (test_climb ht n).1).2.2.2
    have he : (((n+1:Nat):Int),winding P l (n+1))=
        addPoint (1,rise P (climb P l n)) (n,winding P l n) := by
      rw [winding,Int.natCast_succ]
      apply Prod.ext <;> simp only [addPoint] <;> omega
    rw [he,elapsed,climb]
    exact ih.compose hh (show (0:Int)≤1 by decide)

theorem test_elapsed_last (ht : test v P l=true) (n : Nat) :
    LastEastCrossing (seed P l) (n+1:Nat) (elapsed P l (n+1)-1) := by
  have hd := test_delay (test_climb ht n).1
  have hh := (test_elapsed_reference ht n).last_shift hd.2.2.1
  have hp := hd.1
  change LastEastCrossing _ (1+(n:Int)) _ at hh
  rwa [show 1+(n:Int)=((n+1:Nat):Int) by omega,
    show elapsed P l n+(delay P (climb P l n)-1)=elapsed P l (n+1)-1 by
      rw [elapsed];omega] at hh

theorem test_elapsed_strict (ht : test v P l=true) (hij : i<j) :
    elapsed P l i < elapsed P l j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hp := (test_delay (test_climb ht j).1).1
    rw [elapsed]
    by_cases he : i=j
    · rw [he];omega
    have := ih (by omega)
    omega

theorem test_elapsed (ht : test v P l=true) : elapsed P l v.1.toNat=P := by
  have hm := (test_positive ht).1
  have hr := test_elapsed_reference ht v.1.toNat
  obtain ⟨hl,hw⟩ := test_winding ht
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm),hl,hw,Prod.eta] at hr
  have hh := (hr.synced.rigid_clock ht ht (z:=1) (Int.one_mul _).symm).2.2
  omega

theorem test_partial_shift (ht : test v P l=true) (hn : 0<n) (hsmall : n<v.1.toNat)
    (hcycle : climb P l n=l) :
    0<elapsed P l n ∧ elapsed P l n<P ∧
      HighwayFrom (seed P l) 0 (elapsed P l n) (n,winding P l n) := by
  have hlo : 0<elapsed P l n := test_elapsed_strict ht hn
  have hhi := test_elapsed_strict ht hsmall
  rw [test_elapsed ht] at hhi
  have hr := test_elapsed_reference ht n
  rw [hcycle] at hr
  refine ⟨hlo,hhi,?_⟩
  intro j _
  rw [Nat.add_comm j]
  exact ⟨(hr j).1.1,(hr j).1.2.1⟩

#print axioms test_elapsed_reference
#print axioms test_elapsed_last
#print axioms test_elapsed_strict
#print axioms test_elapsed
#print axioms test_partial_shift

end LangtonsAnt.FreshPieces.Fold
