import BasinSluiceExit

/-!
# Every maximal run with two or more contacts pays a third boundary query

The lower rank and peak rank are the two participating levels.
No assumptions about a last visit, a period, or a bound on the
number of events outside this slab are used.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

theorem third (a : Line s q x r m) (h : 2≤m) : Credit 3 (Bonus s q x r m) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,p⟩ := Cove.select a (by omega)
  have v := (p.link.tip p.first.1 p.first.2.1).turn p.seen
  have b := v.time
  obtain ⟨k,rfl⟩ : ∃ k, t=k+2 := ⟨t-2,by omega⟩
  obtain ⟨d,u,y⟩ := pair p hn
  exact y.exit h

theorem halo (a : Line s q x r m) (h : 2≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (2*(m+n)+3) (Fence s q x (x+m) r) := by
  rw [show 2*(m+n)+3=m+n+(m+n+3) by omega]
  exact earn a p (third a h)

end LangtonsAnt.Basin.Sluice
