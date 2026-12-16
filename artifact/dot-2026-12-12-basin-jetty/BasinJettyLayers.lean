import BasinJettyRim

/-!
# Three rows of the occupancy count

Write m for the number of consecutive exposed low contacts (m≥2).
The next two ranks carry at least 3m−1 and 3m−2 distinct queries.
The two junctions at the ends are charged just one apiece, and
the ends of the next rank two apiece.
-/
namespace LangtonsAnt.Basin.Jetty
open Grid Gulf Pier

def EvenLayer (s : State) (q : Bool) (x r : Int) (m i : Nat) : Prop :=
  (x≤(run s i).pos.1 ∧ (run s i).pos.1<x+m ∧ rank s q i=r) ∨
  (x+1≤(run s i).pos.1 ∧ (run s i).pos.1≤x+m ∧ rank s q i=r+2)

def Box (s : State) (q : Bool) (x r : Int) (a b i : Nat) : Prop :=
  x≤(run s i).pos.1 ∧ (run s i).pos.1≤x+a ∧ r≤rank s q i ∧ rank s q i≤r+b

variable {s : State} {q : Bool} {x r : Int} {m n : Nat}

theorem add (a : Row s q x r 1 n) {k l : Nat}
    (b : Row s q (x+1) r k l) (c : Row s q (x+(k+1 : Nat)) r 1 n) :
    Row s q x r (k+2) (n+l+n) := by
  rw [show k+2=1+k+1 by omega]
  apply Row.concat (Row.concat a b)
  rwa [show 1+k=k+1 by omega]

theorem Chain.first (a : Chain s q x r m) : Row s q x r m m := by
  have p : Row s q x r m (1*m) :=
    Row.repeat (fun t l u => one (a.low _ l u) (by omega))
  rwa [Nat.one_mul] at p

theorem Chain.second (a : Chain s q x r m) (h : 2≤m) :
    Row s q x (r+1) (m+1) (3*m-1) := by
  rw [show m+1=m-1+2 by omega,show 3*m-1=1+3*(m-1)+1 by omega]
  apply add
  · exact one (a.ends (t:=x) (by omega) (by omega)).1 (by omega)
  · apply Row.repeat
    intro t l u
    exact Jetty.three (a.pair (t:=t) (by omega) (by omega)).1 (by omega)
  have p := (a.ends (t:=x+(m-1 : Nat)) (by omega) (by omega)).2
  rw [show x+(m-1+1 : Nat)=x+(m-1 : Nat)+1 by omega]
  exact one p (by omega)

theorem Chain.third (a : Chain s q x r m) (h : 2≤m) :
    Row s q (x+1) (r+2) m (3*m-2) := by
  have b : Row s q (x+1) (r+2) (m-2+2) (2+3*(m-2)+2) := by
    apply add
    · exact two (a.pair (t:=x+1) (by omega) (by omega)).2.1 (by omega)
    · apply Row.repeat
      intro t l u
      exact Jetty.three (a.three (t:=t) (by omega) (by omega)) (by omega)
    have p := (a.pair (t:=x+(m-1 : Nat)) (by omega) (by omega)).2.2
    rw [show x+1+(m-2+1 : Nat)=x+(m-1 : Nat)+1 by omega]
    exact two p (by omega)
  rwa [show m-2+2=m by omega,show 2+3*(m-2)+2=3*m-2 by omega] at b

theorem Chain.even (a : Chain s q x r m) (h : 2≤m) :
    Credit (4*m-2) (EvenLayer s q x r m) := by
  rw [show 4*m-2=m+(3*m-2) by omega]
  apply Credit.join a.first (a.third h)
  · exact fun _ p => .inl p
  · exact fun _ p => .inr ⟨p.1,by omega,p.2.2⟩
  intro i p u
  omega

theorem Chain.rows (a : Chain s q x r m) (h : 2≤m) :
    Credit (7*m-3) (Box s q x r m 2) := by
  rw [show 7*m-3=4*m-2+(3*m-1) by omega]
  apply Credit.join (a.even h) (a.second h)
  · intro i p;unfold EvenLayer at p;unfold Box;omega
  · intro i p;unfold Box;omega
  intro i p u
  unfold EvenLayer at p;omega

end LangtonsAnt.Basin.Jetty
