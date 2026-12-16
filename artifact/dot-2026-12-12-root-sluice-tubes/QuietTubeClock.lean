import QuietLoans

/-!
# An aligned four-phase clock for crossed-stripe writes

D is the current stripe depth. For the common time residue of
the two outstanding writes take the latest slot t≤n+1−2D.
Its center t+2D is within one of n. The apparently possible
offset −2 is excluded because every two moves change each
individual coordinate by an odd unit.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Tubes
open Loans (Cross Pair Outstanding)
open BoardTrace (coord Between)

def Clock (n D i t : Nat) :=
  i≤t ∧ i%4=t%4 ∧ n≤t+2*D+1 ∧ t+2*D≤n+1

variable {s : State} {b : Bool} {X : Int} {n i k t D : Nat}

theorem odd (b : Bool) (p : Point) (d : Direction) (c : Bool) :
    (coord b (move (move p d) (turn c d))-coord b p)%2=1 := by
  cases d <;> cases b <;> cases c <;>
    simp [coord,move,turn,Direction.left,Direction.right] <;> omega

theorem half (s : State) (b : Bool) (m : Nat) :
    (coord b (run s (2*m)).pos-coord b s.pos)%2=(m:Int)%2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u := run s (2*m)
    have ht : (coord b (run u 2).pos-coord b u.pos)%2=1 :=
      odd b u.pos (step u).dir ((step u).board (step u).pos)
    unfold u at ht
    rw [←run_add] at ht
    rw [Nat.mul_succ]
    omega

theorem mode (hi : i<n) (hx : coord b (run s i).pos=X) :
    2*Loans.depth s b X n≤n-i+1 ∧
      (n+1-2*Loans.depth s b X n-i)%4≤2 := by
  have hl := Loans.leg (run s i) b (n-i)
  rw [←run_add,Nat.add_sub_of_le (by omega : i≤n),hx] at hl
  unfold Loans.depth
  refine ⟨hl,?_⟩
  apply Classical.byContradiction
  intro hh
  have he : 2*((n-i)/2)=n-i := by omega
  have ht := half (run s i) b ((n-i)/2)
  rw [he,←run_add,Nat.add_sub_of_le (by omega : i≤n),hx] at ht
  omega

theorem positive (h : Cross s b X n) : 0<Loans.depth s b X n := by
  unfold Cross Between at h
  unfold Loans.depth
  omega

theorem clock (hp : Pair s b X i k) (hi : i<n) (hk : k<n) :
    ∃ t, 4≤t ∧ Clock n (Loans.depth s b X n) i t ∧
      Clock n (Loans.depth s b X n) k t ∧ (i+4≤t ∨ k+4≤t) := by
  obtain ⟨h₁,h₂⟩ := mode hi hp.left
  have h₃ := (mode hk hp.right).1
  have h₄ := hp.residue
  have h₅ := Loans.separated hp
  let C := n+1-2*Loans.depth s b X n
  refine ⟨C-(C-i)%4,?_⟩
  unfold C Clock
  omega

theorem first (hc : Clock n (Loans.depth s b X n) i t)
    (hx : coord b (run s i).pos=X) (hi : i<n)
    {j : Nat} (hj : n<j) (he : (run s j).pos=(run s i).pos) :
    t+4*Loans.depth s b X n≤j := by
  have ht := Lag.multiples he.symm (by omega : i≤j)
  have hb := Loans.leg (run s n) b (j-n)
  rw [←run_add,Nat.add_sub_of_le (by omega : n≤j),he,hx] at hb
  unfold Clock Loans.depth at *
  omega

end LangtonsAnt.BlackCountBound.Sluice.Tubes
