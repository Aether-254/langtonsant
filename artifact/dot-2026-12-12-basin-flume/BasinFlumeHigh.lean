import BasinFlumeRows

/-!
# A length-m run has 4m−1 observed even events by n+2

Only the last column in the oriented order uses the two-peak
baseline. Both row estimates use distinct times.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

theorem Strip.pair (a : Strip s q x r m n) (l : x≤z) (u : z<x+m) :
    RowBy s q (z+1) (r+2) 1 n 2 := by
  obtain ⟨i,t,h⟩ := a.active z l u
  exact Flume.pair (a.shelf.turn l u h t) t

theorem Strip.right (a : Strip s false x r m n) (l : x≤z) (u : z+1<x+m) :
    RowBy s false (z+1) (r+2) 1 n 3 := by
  obtain ⟨i,t,h⟩ := a.active z l (by omega)
  obtain ⟨j,w,k⟩ := a.active (z+1) (by omega) u
  obtain ⟨p,b⟩ := a.shelf.joints l (by omega) h t
  have v := elbow p b h t
  have g := a.shelf.turn (by omega) u k w
  rw [show r-(z+1)=r-z-1 by omega] at g
  exact three v t (Flume.right p b v g t w)

theorem Strip.left (a : Strip s true x r m n) (l : x<z) (u : z<x+m) :
    RowBy s true (z+1) (r+2) 1 n 3 := by
  obtain ⟨i,t,h⟩ := a.active z (by omega) u
  obtain ⟨j,w,k⟩ := a.active (z-1) (by omega) (by omega)
  obtain ⟨p,b⟩ := a.shelf.joints (by omega) u h t
  have v := elbow p b h t
  have g := a.shelf.turn (x:=z-1) (by omega) (by omega) k w
  rw [show r-(z-1)=r-z+1 by omega] at g
  exact three v t (Flume.left p v g t w)

theorem Strip.high (a : Strip s q x r m n) (h : 1≤m) :
    RowBy s q (x+1) (r+2) m n (3*m-1) := by
  cases q
  · have t : RowBy s false (x+1) (r+2) (m-1) n (3*(m-1)) := by
      apply RowBy.span
      intro z l u
      have p := a.right (z:=z-1) (by omega) (by omega)
      rwa [show z-1+1=z by omega] at p
    have e := a.pair (z:=x+m-1) (by omega) (by omega)
    rw [show x+m-1+1=x+1+↑(m-1) by omega] at e
    have p := RowBy.concat t e
    rwa [show m-1+1=m by omega,show 3*(m-1)+2=3*m-1 by omega] at p
  have e := a.pair (z:=x) (by omega) (by omega)
  have t : RowBy s true (x+1+↑(1:Nat)) (r+2) (m-1) n (3*(m-1)) := by
    apply RowBy.span
    intro z l u
    have p := a.left (z:=z-1) (by omega) (by omega)
    rwa [show z-1+1=z by omega] at p
  have p := RowBy.concat e t
  rwa [show 1+(m-1)=m by omega,show 2+3*(m-1)=3*m-1 by omega] at p

def Even (s : State) (q : Bool) (x r : Int) (m n i : Nat) :=
  i<n+2 ∧ EvenLayer s q x r m i

theorem Strip.even (a : Strip s q x r m n) (h : 1≤m) :
    Credit (4*m-1) (Even s q x r m n) := by
  rw [show 4*m-1=m+(3*m-1) by omega]
  apply Credit.join a.base (a.high h)
  · exact fun _ e => ⟨e.1,.inl e.2⟩
  · exact fun _ e => ⟨e.1,.inr ⟨e.2.1,by omega,e.2.2.2⟩⟩
  intro i v w
  omega

end LangtonsAnt.Basin.Flume
