import ReefLink

/-!
# Closing the forced square

The two remote returns enter a class with at most three visits. At
least one is white and hence must cross back into the original row.
Follow its predecessors around the square. The previous visit on the
remote row is a white bounce. The saturated edge carries that color
back, too, so all four edges form a return to the same source lane.
The score strictly increases on this return, whereas the only possible
arrival there was the white predecessor of the departing transit.
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

theorem earlier (h : ConsistentWord P r) (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0)
    (hn : pos q s ≠ pos q (!s)) {i j : Nat}
    (hi : i∈cell P r t (pos q s)) (hb : beta r i=s)
    (hj : j∈cell P r t (pos q s)) (ha : alpha r j=s) :
    score P r j ≤ score P r i := by
  obtain ⟨hi,vi⟩ := List.mem_filter.mp hi
  obtain ⟨hj,vj⟩ := List.mem_filter.mp hj
  have pi := q.touch hi (.inr hb)
  have pj := q.touch hj (.inl ha)
  simp only [List.length_eq_zero_iff.mp he,List.not_mem_nil,or_false] at pi pj
  have xu := lane_prior_eq q.wu_pre
  have xd := lane_prior_eq q.wd_pre
  have su := score_prior h hk (mem_layerPhases.mp q.up_mem).1
    (mem_layerPhases.mp q.wu_mem).1 q.wu_pre
  have sd := score_prior h hk (mem_layerPhases.mp q.down_mem).1
    (mem_layerPhases.mp q.wd_mem).1 q.wd_pre
  have au := q.up_alpha
  have ad := q.down_alpha
  cases s <;> simp [pos,lead] at hn vi vj <;> grind

theorem blocked (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0)
    (hn : pos q s ≠ pos q (!s)) (p : Outlet q s) : False := by
  let x := pos q s
  let u := jump P r s x
  let E := edge t s
  let H := neighbor t s
  let k := (wordDrift P r).1
  have ht := q.odd
  have ho : E%2=0 := by cases s <;> simp [E,edge] <;> omega
  have hp : H%2=1 := by cases s <;> simp [H,neighbor] <;> omega
  have h₁ : edge E s=H := by cases s <;> simp [H,E,neighbor,edge] <;> omega
  have h₂ : edge H (!s)=E := by cases s <;> simp [H,E,neighbor,edge] <;> omega
  have h₃ : edge E (!s)=t := by cases s <;> simp [E,edge]
  have xk : x%k=x := Int.emod_emod _ _
  have uk : u%k=u := Int.emod_emod _ _
  have s₀ : (x+stride t s)%k=x := by simpa [stride,ht] using xk
  have s₁ : (x+stride E s)%k=u := by simp [stride,ho,u,jump,delta,k]
  have s₂ : (u+stride H (!s))%k=u := by simpa [stride,hp] using uk
  have s₃ : (u+stride E (!s))%k=x := by
    change (((x+delta s)%k)+stride E (!s))%k=x
    rw [Int.emod_add_emod,Int.add_assoc,show delta s+stride E (!s)=0 by cases s <;> simp [stride,ho,delta],
      Int.add_zero,xk]
  have step (i : Nat) (hi : i∈cell P r E x) :
      nextPhase P i ∈ cell P r H u ∧ score P r (nextPhase P i)=score P r i+tick P r E s := by
    obtain ⟨hh,_,hs⟩ := forward h hz hi (forced p.empty hi) s₁
    rw [h₁] at hh
    exact ⟨hh,hs⟩
  obtain ⟨m,hm,am,cm⟩ := bright h hz p.short p.enter
  change m∈cell P r E u at hm
  have bm : beta r m=(!s) := by
    have := even_white hm ho cm
    rw [am] at this
    cases s <;> simpa using this.symm
  obtain ⟨hw,aw,sw⟩ := forward h hz hm bm s₃
  rw [h₃] at hw
  rw [Bool.not_not] at aw
  have am' : alpha r m=(!(!s)) := by simpa using am
  have hm' : m∈cell P r (edge H (!s)) u := by rwa [h₂]
  obtain ⟨j,hj,bj,_,sm⟩ := backward h hz hm' am' s₂ uk
  have cj := odd_return hj hp ((blank p.blank hj).trans bj.symm)
  have hj' : j∈cell P r (edge E s) u := by rwa [h₁]
  obtain ⟨a,ha,_,eaj,sj⟩ := backward h hz hj' (blank p.blank hj) s₁ xk
  have hh : (cell P r H u).length ≤ (cell P r E x).length :=
    Nat.le_of_eq (p.finish.trans p.start.symm)
  have ca := (Reef.transport h hz hk (nextPhase P) hh step ha).2
  rw [eaj,cj] at ca
  have aa : alpha r a=(!s) := (even_white ha ho ca.symm).trans
    (congrArg Bool.not (forced p.empty ha))
  obtain ⟨i,hi,bi,_,sa⟩ := backward h hz (t:=t) ha aa s₀ xk
  have back := earlier h hk q he hn hi bi hw aw
  have sum : tick P r t s+tick P r E s+tick P r H (!s)+tick P r E (!s) = 4*k := by
    cases s <;> simp [tick,stride,ht,hp,ho,k] <;> omega
  unfold k at sum
  omega

theorem nine (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) :
    9 ≤ visits P r (neighbor t s) := by
  apply Classical.byContradiction
  intro hn
  have hv : visits P r (neighbor t s) ≤ 8 := by omega
  exact blocked h hz hk q he (thin h hz hk q he hm ha hv).sep (outlet h hz hk q he hm ha hv)

end LangtonsAnt.OddTransit.Reef
