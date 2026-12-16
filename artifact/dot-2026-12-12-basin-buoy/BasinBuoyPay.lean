import BasinBuoyLine

/-!
# A separate replacement for the high row

The entering endpoint is counted three times instead of twice.
We reconstruct all three rows from disjoint column credits; we
do not add a purportedly new time to an unspecified witness.
-/
namespace LangtonsAnt.Basin.Buoy
open Grid Gulf Pier Jetty

variable {s : State} {q : Bool} {x r : Int} {m n u v k : Nat}

theorem stitch (a : Row s q (x+1) (r+2) 1 u)
    (b : Row s q (x+2) (r+2) k (3*k))
    (c : Row s q (x+(k+2 : Nat)) (r+2) 1 v) :
    Row s q (x+1) (r+2) (k+2) (u+3*k+v) := by
  rw [show k+2=1+k+1 by omega]
  apply Row.concat
  · apply Row.concat a
    rwa [show x+1+(1 : Nat)=x+2 by omega]
  rwa [show x+1+(1+k : Nat)=x+(k+2 : Nat) by omega]

theorem Line.third (a : Line s q x r m) (h : 2≤m) :
    Row s q (x+1) (r+2) m (3*m-1) := by
  have b : Row s q (x+2) (r+2) (m-2) (3*(m-2)) := by
    apply Row.repeat
    intro t l u
    exact Jetty.three (a.chain.three (t:=t) (by omega) (by omega)) (by omega)
  cases q
  · have c : Row s false (x+(m-2+2 : Nat)) (r+2) 1 2 := by
      rw [show x+(m-2+2 : Nat)=x+(m-1 : Nat)+1 by omega]
      exact Jetty.two (a.chain.pair (t:=x+(m-1 : Nat)) (by omega) (by omega)).2.2 (by omega)
    have p := stitch (a.left (by omega)) b c
    rwa [show m-2+2=m by omega,show 3+3*(m-2)+2=3*m-1 by omega] at p
  have c : Row s true (x+(m-2+2 : Nat)) (r+2) 1 3 := by
    rw [show m-2+2=m by omega];exact a.right (by omega)
  have l : Row s true (x+1) (r+2) 1 2 :=
    Jetty.two (a.chain.pair (t:=x+1) (by omega) (by omega)).2.1 (by omega)
  have p := stitch l b c
  rwa [show m-2+2=m by omega,show 2+3*(m-2)+3=3*m-1 by omega] at p

theorem Line.even (a : Line s q x r m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n) (EvenLayer s q x r m) := by
  apply Credit.join a.chain.first p
  · exact fun _ e => .inl e
  · exact fun _ e => .inr ⟨e.1,by omega,e.2.2⟩
  intro i u v
  omega

theorem Line.odd (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+1) (OddLayer s q x r m) := by
  have nz (i) (he : EvenLayer s q x r m i) : 0<i := by
    apply Nat.pos_of_ne_zero
    intro hn
    subst i
    unfold EvenLayer at he
    rw [run_zero] at he
    have := a.chain.start
    omega
  apply (a.even p).neighbors (by omega) nz
  · intro i e
    apply a.chain.adjacent e
    have d := (Jetty.next s q (i-1)).symm
    have := nz i e
    rwa [show i-1+1=i by omega] at d
  exact fun i e => a.chain.adjacent e (Jetty.next _ _ _)

theorem Line.pay (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+(m+n+1)) (Box s q x r (m+1) 3) := by
  apply Credit.join (a.even p) (a.odd h p)
  · intro i e;unfold EvenLayer at e;unfold Box;omega
  · intro i e;unfold OddLayer at e;unfold Box;omega
  intro i e f
  unfold EvenLayer at e
  unfold OddLayer at f
  omega

end LangtonsAnt.Basin.Buoy
