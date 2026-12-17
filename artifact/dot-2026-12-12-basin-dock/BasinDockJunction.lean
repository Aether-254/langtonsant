import BasinDockReads

/-!
# Order through the shared junction

Parameterize the two low sites as (x−1,y+1) and (x,y) in signed
coordinates. The three-hit peak belongs to the earlier loop.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {x y r : Int} {i j n t : Nat}

theorem rightward (u : Tip s false (x-1) (y+1)) (v : Tip s false x y)
    (a : EndFree s false (x-1) (y+1))
    (l : ¬Credit 4 (Touch s false (x-1+1) (y+1+1)))
    (r : ¬Credit 3 (Touch s false (x+1) (y+1))) :
    ∃ n, Pass s false (x-1) (y+1) x y n := by
  obtain ⟨t,b,z,w,f⟩ := weak v r
  have j := v.limits.1
  have k : Pier.Hit s false x y t true := ⟨z.trans b.up.here,w⟩
  obtain ⟨i,hi,e⟩ := k.fresh j.clear
  have ne := e.diff k
  have t0 : South s false x y (t+4) := b.low
  have p : West s false x y i := by
    rcases (j.matching e b.up (by change i<t+4;omega)).1 with ⟨_,h⟩|⟨h,_⟩
    · exact False.elim ((j.ports b.up.here).2 ⟨t0,h⟩)
    exact h
  have left := u.turn (i:=i+1) p
  have corner : Touch s false (x-1+1) (y+1+1) (t-1) := by
    rw [show x-1+1=x by omega,show y+1+1=y+2 by omega]
    exact (j.black k).1
  have eq := entry u left a l (by omega : i+1≤t) corner
  have := left.time
  obtain ⟨n,rfl⟩ : ∃ n,i=n+1 := ⟨i-1,by omega⟩
  rw [show t=n+5 by omega] at b w f
  exact ⟨n,left,a,b,w,f⟩

theorem leftward (u : Tip s true (x-1) (y+1)) (v : Tip s true x y)
    (a : EndFree s true x y)
    (l : ¬Credit 3 (Touch s true (x-1+1) (y+1+1)))
    (r : ¬Credit 4 (Touch s true (x+1) (y+1))) :
    ∃ n, Pass s true x y (x-1) (y+1) n := by
  obtain ⟨t,b,z,w,f⟩ := weak u l
  have j := v.limits.1
  have e' := b.east
  rw [show x-1+1=x by omega,show y+1-1=y by omega] at e'
  have k : Pier.Hit s true x y t true := ⟨z.trans e'.here,w⟩
  obtain ⟨i,hi,e⟩ := k.fresh j.clear
  have ne := e.diff k
  have t0 : West s true x y (t+4) := b.low
  have p : South s true x y i := by
    rcases (j.matching e e' (by change i<t+4;omega)).1 with ⟨h,_⟩|⟨_,h⟩
    · exact h
    exact False.elim ((j.ports e'.here).2 ⟨h,t0⟩)
  have right := v.turn (i:=i+1) p
  have corner : Touch s true (x+1) (y+1) (t-1) := (j.black k).2
  have eq := entry v right a r (by omega : i+1≤t) corner
  have := right.time
  obtain ⟨n,rfl⟩ : ∃ n,i=n+1 := ⟨i-1,by omega⟩
  rw [show t=n+5 by omega] at b w f
  exact ⟨n,right,a,b,w,f⟩

end LangtonsAnt.Basin.Dock
