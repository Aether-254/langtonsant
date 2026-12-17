import BasinCanalReport
import BasinLockReport

/-!
# A finite lower barrier, checked for just n+3 queried states

A low in the first n observations needs its four-step
return and the successor of that return. The last junction
may touch an adjacent low at n+1. The extra rim tick permits
that low's color and uniqueness to be determined locally.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

structure Ledge (s : State) (q : Bool) (x y : Int) (n : Nat) : Prop where
  side : s.pos.1<x
  clear : Clear s x
  below : ∀ i, i<n+3 → ¬Touch s q x (y-1) i
  left : ∀ i, i<n+3 → ¬Touch s q (x-1) y i

theorem Ledge.near (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2) :
    ((run s (i-1)).pos≠(x,sign q (y-1)) ∧ (run s (i+1)).pos≠(x,sign q (y-1))) ∧
    ((run s (i-1)).pos≠(x-1,sign q y) ∧ (run s (i+1)).pos≠(x-1,sign q y)) := by
  have := p.pos a.side
  exact ⟨⟨a.below _ (by omega),a.below _ (by omega)⟩,
    a.left _ (by omega),a.left _ (by omega)⟩

theorem Ledge.color (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2) :
    readColor s i=(if q then (run s i).dir.horizontal else !(run s i).dir.horizontal) := by
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(x,sign q y) :=
    (Gap.came s (p.pos a.side)).symm.trans p
  have hout : (run s (i+1)).pos=move (x,sign q y) (turn (readColor s i) d) :=
    congrArg (fun z => move z (turn (readColor s i) d)) p
  obtain ⟨u,w⟩ := a.near p v
  rw [hout] at u w
  change readColor s i=(if q then d.horizontal else !d.horizontal)
  cases q <;> cases hd : d <;> cases hc : readColor s i <;>
    simp [hd,hc,sign,turn,Direction.left,Direction.right,Direction.horizontal,move,
      Prod.ext_iff] at hin u w ⊢ <;> omega

theorem Ledge.white (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2) :
    readColor s i=false := by
  have u : Pier.Hit s q x (y-1) i (readColor s i) :=
    ⟨by rw [show y-1+1=y by omega];exact p,rfl⟩
  obtain ⟨j,h,g⟩ := u.fresh a.clear
  have t := g.here
  rw [show y-1+1=y by omega] at t
  have c := g.color
  rw [a.color t (by omega)] at c
  rw [a.color p v,same_cell_same_axis s (Eq.trans p (Eq.symm t))]
  exact c

theorem Ledge.mark (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2) :
    Mark s q x y := by
  have c := a.color p v
  rw [a.white p v] at c
  have hh : (x+sign q y+(if (run s i).dir.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s i
    unfold Touch at p
    rw [axisParity,p] at this
    exact this
  unfold Mark
  cases q <;> cases b : (run s i).dir.horizontal <;> simp [b] at c hh ⊢ <;> omega

theorem Ledge.once (a : Ledge s q x y n) (p : Touch s q x y i) (v : i<n+2)
    (b : Touch s q x y j) (w : j<n+2) : i=j := by
  have stop (i j) (hi : Touch s q x y i) (hj : Touch s q x y j)
      (lt : i<j) (u : j<n+2) : False := by
    have t : Pier.Hit s q x (y-1) i false :=
      ⟨by rw [show y-1+1=y by omega];exact hi,a.white hi (by omega)⟩
    have f : Pier.Hit s q x (y-1) j false :=
      ⟨by rw [show y-1+1=y by omega];exact hj,a.white hj u⟩
    obtain ⟨k,_,hk,z⟩ := t.between f lt
    have g := z.here
    rw [show y-1+1=y by omega] at g
    have := z.color
    rw [a.white g (by omega)] at this
    contradiction
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => stop j i b p h v)
    (Nat.le_of_not_gt fun h => stop i j p b h w)

end LangtonsAnt.Basin.Flume
