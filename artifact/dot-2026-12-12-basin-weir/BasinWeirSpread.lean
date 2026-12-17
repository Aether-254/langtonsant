import BasinWeirBusy

/-!
# Three consecutive tips have a peak with four visits

Only the three low contacts and their exposed junctions are
assumed. A fourth query at one of the three peak sites is
forced, including when that site is at an end of the run.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

def Heavy (s : State) (q : Bool) (x y : Int) : Prop :=
  Credit 4 (Touch s q (x+1) (y+1))

variable {s : State} {q : Bool} {x y : Int}

theorem adjacent (l : Tip s q x y) (r : Tip s q (x+1) (y-1))
    (h : Tie s q (x+1) (y-1)) : Heavy s q x y ∨ Heavy s q (x+1) (y-1) := by
  obtain ⟨i,k,j,a,b,u,v,w⟩ := h
  rcases r.limits.1.white u with ⟨p,t⟩ | ⟨p,t⟩
  · exact .inr (south_push r u v w a b p t)
  exact .inl (west_push l u v w a b t p)

theorem pressure (a : Tip s q x y) (l : At s q (x-1) (y+1))
    (r : At s q (x+1) (y-1)) (h : ¬Heavy s q x y) :
    Tie s q x y ∨ Tie s q (x+1) (y-1) := by
  obtain ⟨_,_,_,f⟩ := a.up.paired.mp ⟨a.low,l⟩
  obtain ⟨_,_,_,g⟩ := a.east.paired.mp ⟨r,by
    rw [show x+1-1=x by omega,show y-1+1=y by omega]
    exact a.low⟩
  have u := f.right_pair a.limits.1
  have v := g.north_pair a.limits.2
  rw [show y-1+2=y+1 by omega,show y-1+1=y by omega] at v
  obtain ⟨i,k,j,d,t⟩ := spill a (Marina.neighbors a l r) u v h
  rcases t with ⟨p,e,w⟩|⟨p,e,w⟩
  · exact .inl (tie_left a d p e w)
  exact .inr (tie_right a d p e w)

theorem spread (a : Tip s q x y) (l : Tip s q (x-1) (y+1))
    (r : Tip s q (x+1) (y-1)) :
    Heavy s q (x-1) (y+1) ∨ Heavy s q x y ∨ Heavy s q (x+1) (y-1) := by
  by_cases h : Heavy s q x y
  · exact .inr (.inl h)
  rcases pressure a l.low r.low h with u|u
  · have z := adjacent l
    rw [show x-1+1=x by omega,show y+1-1=y by omega] at z
    exact .inl ((z a u).resolve_right h)
  exact .inr (adjacent a r u)

end LangtonsAnt.Basin.Weir
