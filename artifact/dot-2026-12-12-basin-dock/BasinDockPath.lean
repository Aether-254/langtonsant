import BasinSpitReport

/-!
# Timing at a two-hit peak

If there are at most two visits to a peak, the entrance must be
white. Its three-white orbit goes around the neighboring square
as well. The transfer through the shared junction is black,
since otherwise there would be a second visit to the same low.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {x y r : Int} {i j n t : Nat}

theorem sides (v : Turn s q x y (i+2)) :
    readColor s (i+1)=false ∧ readColor s (i+3)=false := by
  cases q
  · exact ⟨v.east.color,v.up.color⟩
  exact ⟨v.up.color,v.east.color⟩

theorem prior_peak (e : Tip s q x y) (v : Turn s q x y (i+2))
    (h : readColor s i=true) : ∃ j, j<i ∧ Touch s q (x+1) (y+1) j := by
  have c := v.corner
  rw [Nat.add_sub_cancel] at c
  have u : Pier.Hit s q (x+1) y i true := ⟨c,h⟩
  obtain ⟨j,p,t⟩ := u.fresh e.limits.2.clear
  have := t.diff u
  exact ⟨j,by omega,t.here⟩

theorem first_peak (e : Tip s q x y) (v : Turn s q x y (i+2))
    (h : ¬Credit 3 (Touch s q (x+1) (y+1))) : readColor s i=false := by
  cases w : readColor s i
  · rfl
  obtain ⟨j,p,t⟩ := prior_peak e v w
  obtain ⟨l,u,_⟩ := Weir.return_loop v
  rw [Nat.add_sub_cancel] at l
  apply False.elim
  apply h
  refine ⟨[j,i,i+2+2],by simp;omega,rfl,?_⟩
  intro a ma
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl|rfl|rfl <;> assumption

theorem weak (e : Tip s q x y) (h : ¬Credit 3 (Touch s q (x+1) (y+1))) :
    ∃ t, Turn s q x y (t+3) ∧ (run s t).pos=(run s (t+4)).pos ∧
      readColor s t=true ∧ readColor s (t+1)=false := by
  obtain ⟨n,p⟩ := e.low
  have v := e.turn p
  have hn := v.time
  have h0 := v.corner.pos e.limits.2.side
  obtain ⟨t,rfl⟩ : ∃ t,n=t+3 := ⟨n-3,by omega⟩
  have a := first_peak e v h
  have b := (sides v).1
  have w : (run s t).pos=(run s (t+4)).pos := (Buoy.orbit a b v.mid).symm
  have ht : 0<t := by
    cases q
    · have u := v.up.here
      change Touch s false x (y+1) (t+4) at u
      exact Touch.pos (i:=t) (w.trans u) e.limits.1.side
    have u := v.east.here
    change Touch s true (x+1) (y-1+1) (t+4) at u
    exact Touch.pos (i:=t) (w.trans u) e.limits.2.side
  refine ⟨t,v,w,?_,a⟩
  cases z : readColor s t
  · obtain ⟨j,rfl⟩ : ∃ j,t=j+1 := ⟨t-1,by omega⟩
    have eq : (run s j).pos=(run s (j+4)).pos := (Buoy.orbit z a b).symm
    have := e.limits.1.low _ _ (eq.trans p) p
    omega
  rfl

theorem entry (e : Tip s q x y) (v : Turn s q x y i) (a : EndFree s q x y)
    (h : ¬Credit 4 (Touch s q (x+1) (y+1))) (b : i≤t)
    (z : Touch s q (x+1) (y+1) (t-1)) : t+3=i+6 := by
  have := v.time
  obtain ⟨n,rfl⟩ : ∃ n,i=n+2 := ⟨i-2,by omega⟩
  obtain ⟨l,u,_⟩ := Weir.return_loop v
  rw [Nat.add_sub_cancel] at l
  have p := Buoy.prior (l.pos e.limits.2.side) (sides v).1 v.mid (v.first e a)
  obtain ⟨j,g,r⟩ := prior_peak e v p
  have := Weir.cover r l u g (by omega) h z
  omega

end LangtonsAnt.Basin.Dock
