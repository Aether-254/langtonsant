import BasinCisternHub

/-!
# The hub forces an extra visit at a peak

The first peak already has its strict antecedent because it reads
black on a formerly white site. The starting margin leaves room to
look two ticks before that read. The hub then forces either a third
query on the late peak or a fourth on the early peak.
-/
namespace LangtonsAnt.Basin.Cistern
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dock

variable {s : State} {q : Bool} {x y r z w : Int} {i j n t : Nat}

theorem clash (p : Pass s q x y z w n) (e : Tip s q x y) (b : s.pos.1<x-1)
    (l : ¬Credit 4 (Touch s q (x+1) (y+1)))
    (r : ¬Credit 3 (Touch s q (z+1) (w+1))) : False := by
  have hn : 2≤n := by
    have c := p.early.corner
    rw [Nat.add_sub_cancel] at c
    have d := congrArg Prod.fst c
    have f := (Delta.distance s n).2
    dsimp only at d
    omega
  obtain ⟨t,rfl⟩ : ∃ t, n=t+2 := ⟨n-2,by omega⟩
  have pat := p.pattern e
  obtain ⟨j,jl,jp⟩ := Dock.prior_peak e p.early pat.1
  obtain ⟨l1,l2,_⟩ := Weir.return_loop p.early
  rw [Nat.add_sub_cancel] at l1
  rcases bridge pat with g|g
  · obtain ⟨r1,r2,_⟩ := Weir.return_loop p.late
    rw [show t+2+8-2=t+8 by omega] at r1
    have r0 : Touch s q (z+1) (w+1) t := g.trans r2
    apply r
    refine ⟨[t,t+8,t+12],by simp,rfl,?_⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
  have late : Touch s q (x+1) (y+1) (t+14) := g.trans l1
  have f := Weir.cover jp l1 l2 jl (by omega) l late
  omega

end LangtonsAnt.Basin.Cistern
