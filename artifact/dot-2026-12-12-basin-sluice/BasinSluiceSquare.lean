import BasinSluiceLaunch

/-!
# The first transfer lands on the neighboring peak

The neighbor may be outside the selected run. Internal hub
arguments below must establish its membership separately.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem shape (p : Point) (v : Direction)
    (a : height q p=r+3) (h : height q (move p v)=r+2)
    (x0 : p.1=(move p v).1+lead q) :
    let b := move (move (move p v) v.left) v.left.left
    height q b=r+2 ∧ p.1=b.1+lead (!q) ∧
      move b v.left.left.left=p := by
  cases q <;> cases v <;>
    simp [height,move,Direction.left,sign,lead] at a h x0 ⊢ <;> omega

theorem square (a : First s q x r m (k+2)) (e : EvenLayer s q x r m k) :
    rank s q (k+6)=r+2 ∧
    (run s (k-1)).pos.1=(run s (k+6)).pos.1+lead (!q) ∧
    (readColor s (k+6)=true → (run s (k+7)).pos=(run s (k-1)).pos) := by
  have l := length a.link e
  have g := incoming a e (by omega)
  have r0 := (a.before e (by omega)).2.2
  unfold rank at r0 g
  have came := Gap.came s (by omega : 0<k)
  rw [came] at g r0
  have f := shape _ _ g.1 r0 g.2
  have u := launch a
  obtain ⟨i,j,_⟩ := Cistern.five u.peak u.first u.low u.third u.back
  have b := Cistern.next s (k+5)
  have t := Cistern.black u.pass
  rw [i] at t
  rw [j,came,t] at b
  unfold rank
  rw [b]
  refine ⟨f.1,f.2.1,?_⟩
  intro y
  rw [Cistern.next s (k+6),b,Cistern.black y,t]
  exact f.2.2

theorem loop (a : First s q x r m (k+2)) (e : EvenLayer s q x r m k) :
    rank s q (k+1)=r+1 ∧ rank s q (k+2)=r ∧ rank s q (k+3)=r+1 ∧
      rank s q (k+4)=r+2 ∧ rank s q (k+5)=r+1 ∧ rank s q (k+6)=r+2 := by
  have p := (a.before e (by omega)).2.2
  have y := a.first.2.2
  have u := launch a
  have w := Buoy.orbit u.first u.low u.third
  have z := Buoy.orbit u.low u.third u.back
  have f : rank s q (k+4)=rank s q k := congrArg (height q) w
  have t : rank s q (k+5)=rank s q (k+1) := congrArg (height q) z
  have := rank_step s q k
  have u1 := rank_step s q (k+1)
  rw [show k+1+1=k+2 from rfl] at u1
  have u2 := rank_step s q (k+2)
  rw [show k+2+1=k+3 from rfl] at u2
  have u3 := rank_step s q (k+3)
  rw [show k+3+1=k+4 from rfl] at u3
  have j : rank s q (k+1)=r+1 := by omega
  have l : rank s q (k+3)=r+1 := by omega
  exact ⟨j,y,l,f.trans p,t.trans j,(square a e).1⟩

end LangtonsAnt.Basin.Sluice
