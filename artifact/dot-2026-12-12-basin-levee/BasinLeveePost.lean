import BasinLeveeClaim

/-!
# Exit-leg demand: a fifth peak visit with no opposite-incidence premise

If the low's return endpoint is the first induced visit, the
entrance four steps earlier cannot have used the demanding
junction. It used the opposite junction, so it was black.
An earlier white is a fifth query, distinct from the entrance
and all three induced visits.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

def Five (s : State) (q : Bool) (x y : Int) : Prop :=
  Credit 5 (Touch s q (x+1) (y+1))

variable {s : State} {q side : Bool} {x y : Int} {i k j n t m : Nat}

theorem lit (a : Tip s q x y) (p : Touch s q (x+1) (y+1) n)
    (v : Via s q x y side n) (w : readColor s n=false) : Via s q x y (!side) n := by
  have u := Weir.route a.limits.1.mark p (p.pos a.limits.2.side)
  simp only [w,Bool.false_eq_true,ite_false] at u
  cases side
  · exact u.mpr v
  exact u.mp v

theorem both (a : Tip s q x y) (p : Touch s q (x+1) (y+1) n)
    (v : Via s q x y side n) (w : Via s q x y (!side) n) : readColor s n=false := by
  cases side
  · exact clear_turn a p w v
  exact clear_turn a p v w

theorem Claim.partner (d : Claim s q x y side t i k j) :
    Touch s q (x+1) (y+1) (endAt q (!side) t) ∧
    Via s q x y (!side) (endAt q (!side) t) ∧
    ¬(readColor s i=false ∧ readColor s (endAt q (!side) t)=false) := by
  obtain ⟨p,u,v,w,bad⟩ := Weir.legs d.loop
  rw [d.on_loop]
  cases side
  · exact ⟨u,w,bad⟩
  exact ⟨p,v,fun h => bad ⟨h.2,h.1⟩⟩

theorem five (d : Claim s q x y side t i k j) (p : Touch s q (x+1) (y+1) n)
    (r : Touch s q (x+1) (y+1) m) (hn : n≠i ∧ n≠k ∧ n≠j)
    (hm : m≠i ∧ m≠k ∧ m≠j) (ne : n≠m) : Five s q x y := by
  have := d.less
  have := d.more
  refine ⟨[n,m,i,k,j],by simp;omega,rfl,?_⟩
  intro z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact p
  · exact r
  · exact d.early
  · exact d.middle
  exact d.late

theorem Claim.post (d : Claim s q x y side t i k j) (a : Tip s q x y)
    (e : i=t+2) : Five s q x y := by
  obtain ⟨p,v,_⟩ := d.partner
  have less : endAt q (!side) t < i := by
    have := d.on_loop
    cases q <;> cases side <;> simp [endAt,arm,leg] at this ⊢ <;> omega
  have dark : readColor s (endAt q (!side) t)=true := by
    cases c : readColor s (endAt q (!side) t)
    · have h := lit a p v c
      rw [Bool.not_not] at h
      have := d.least _ p h
      omega
    rfl
  have b : Pier.Hit s q (x+1) y (endAt q (!side) t) true := ⟨p,dark⟩
  obtain ⟨n,hn,w⟩ := b.fresh a.limits.2.clear
  have ne := w.diff b
  have := d.less
  have := d.more
  exact five d p w.here (by omega) (by omega) (by omega)

theorem East.five (a : Tip s false x y) (d : East s false x y) : Five s false x y := by
  obtain ⟨_,_,_,_,u⟩ := d.claim a
  exact u.post a u.on_loop

theorem Westward.five (a : Tip s true x y) (d : Westward s true (x+1) (y-1)) :
    Five s true x y := by
  obtain ⟨_,_,_,_,u⟩ := d.claim a
  exact u.post a u.on_loop

theorem double (a : Tip s q x y) (d : East s q x y) (e : Westward s q (x+1) (y-1)) :
    Five s q x y := by
  cases q
  · exact d.five a
  exact e.five a

end LangtonsAnt.Basin.Levee
