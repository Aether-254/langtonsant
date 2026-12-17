import BasinSluiceOrder

/-!
# The first low is bracketed by a forced six-turn word

The query two ticks before the first low is black by the untouched
exit leg. Repeating the white entry site four steps later must
then read black because the intervening reads are all white.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

structure Launch (s : State) (k : Nat) : Prop where
  peak : readColor s k=true
  first : readColor s (k+1)=false
  low : readColor s (k+2)=false
  third : readColor s (k+3)=false
  back : readColor s (k+4)=false
  pass : readColor s (k+5)=true

theorem between {b : Bool} (a : readColor s i=b) (v : readColor s j=b)
    (p : (run s i).pos=(run s j).pos) (l : i<j) :
    ∃ n, i<n ∧ n<j ∧ (run s n).pos=(run s i).pos ∧ readColor s n=(!b) := by
  let x := (run s i).pos.1
  let y := (run s i).pos.2-1
  have t : Touch s false x (y+1) i := by simp [Touch,x,y,sign]
  have e : Pier.Hit s false x y i b := ⟨t,a⟩
  have g : Pier.Hit s false x y j b := ⟨p.symm.trans t,v⟩
  obtain ⟨n,h,c,w⟩ := e.between g l
  exact ⟨n,h,c,w.here.trans t.symm,w.color⟩

theorem launch (a : First s q x r m (k+2)) : Launch s k := by
  have t := a.link.tip a.first.1 a.first.2.1
  have u := t.turn a.seen
  obtain ⟨w,v⟩ := Dock.sides u
  have h := u.corner
  rw [Nat.add_sub_cancel] at h
  have b := Buoy.prior (h.pos t.limits.2.side) w u.mid (a.exit a.first.1 a.first.2.1 u)
  have f := Dock.flip u b
  refine ⟨b,w,u.mid,v,f,?_⟩
  cases z : readColor s (k+5)
  · obtain ⟨j,l,g,_,c⟩ := between w z (Buoy.orbit u.mid v f).symm (by omega)
    have m := u.mid
    rcases show j=k+2 ∨ j=k+3 ∨ j=k+4 by omega with rfl|rfl|rfl <;>
      simp only [m,v,f,Bool.not_false] at c <;> contradiction
  rfl

end LangtonsAnt.Basin.Sluice
