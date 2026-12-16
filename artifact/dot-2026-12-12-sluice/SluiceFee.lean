import SluiceTest

/-!
# What failure of both local tests costs

Six visits, concentrated at no more than five distinct sites.
This is a local necessary condition, not its converse.
-/
namespace LangtonsAnt.Pigment.Sluice
set_option maxHeartbeats 890000
variable {s : State} {n : Nat} {q : Int → Nat}

def Six (q : Int → Nat) :=
  ∃ L : List Int, L.Nodup ∧ 3≤L.length ∧ L.length≤5 ∧
    (∀ j∈L, 0<q j) ∧ 6≤(L.map q).sum

structure Blocked (q : Int → Nat) : Prop where
  disabled : ¬Open q
  central : q 2=2 ∨ q 2=3
  bound : ∀ i, q i≤4
  fee : Six q

theorem left (h : 1≤q 0) (u : 3≤q 1) (v : 2≤q 2) : Six q := by
  refine ⟨[0,1,2],by decide,by decide,by decide,?_,?_⟩
  · intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem right (h : 1≤q 1) (u : 2≤q 2) (v : 1≤q 3) (w : 1≤q 4)
    (l : 4≤q 2+q 3) : Six q := by
  refine ⟨[1,2,3,4],by decide,by decide,by decide,?_,?_⟩
  · intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem far {i : Int} (h : 1≤q 1) (u : 2≤q 2) (l : 3≤q 2+q 3)
    (b : 5≤i) (v : 1≤q i) (w : 1≤q (i+1)) : Six q := by
  by_cases k : q 3=0
  · refine ⟨[1,2,i,i+1],by simp;omega,by simp,by simp,?_,?_⟩
    · intro j m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl <;> omega
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  refine ⟨[1,2,3,i,i+1],by simp;omega,by simp,by simp,?_,?_⟩
  · intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Fresh.pair {i : Int} (e : Fresh s n) (v : i=0 ∨ 3≤i)
    (w : upperHits s n i≠0) : 1≤histogram s n i ∧ 1≤histogram s n (i+1) := by
  have a := row_sum e (by omega : i≠2)
  have b := row_sum e (by omega : i+1≠2)
  rw [Int.add_sub_cancel] at b
  omega

theorem Fresh.cost (e : Fresh s n) (z : ¬Open (histogram s n)) :
    Six (histogram s n) := by
  have t := fun u => z (e.test.mpr u)
  have a := row_sum e (by decide : (1:Int)≠2)
  have b := row_sum e (by decide : (3:Int)≠2)
  have c : upperHits s n 1=1 := e.fixed
  rw [show (1-1:Int)=0 by rfl,c] at a
  rw [show (3-1:Int)=2 by rfl] at b
  have q : histogram s n 2=3 ↔ upperHits s n 2=0 := e.three
  have v : 2≤histogram s n 2 := by
    unfold histogram
    have w := e.list;omega
  by_cases x : upperHits s n 0=0
  · by_cases y : upperHits s n 3=0
    · have i : ∃ i≥5, upperHits s n i≠0 := by
        apply Classical.byContradiction
        intro l
        exact t (.inr ⟨x,y,fun j m => Classical.byContradiction fun w => l ⟨j,m,w⟩⟩)
      obtain ⟨j,m,k⟩ := i
      obtain ⟨h,u⟩ := e.pair (.inr (by omega)) k
      exact Sluice.far (by omega) v (by omega) m h u
    obtain ⟨h,u⟩ := e.pair (.inr (by decide)) y
    exact right (by omega) v h u (by omega)
  exact left (e.pair (.inl rfl) x).1 (by omega) v

theorem Fresh.blocked (e : Fresh s n) (z : ¬Open (histogram s n)) :
    Blocked (histogram s n) := by
  have v : histogram s n 2≠5 := fun h => z (.inl h)
  have u : histogram s n 2=2 ∨ histogram s n 2=3 := by
    unfold histogram at v ⊢
    have w := e.list;omega
  refine ⟨z,u,?_,e.cost z⟩
  intro i
  by_cases k : i=2
  · rw [k];omega
  exact e.bound k

#print axioms left
#print axioms right
#print axioms far
#print axioms Fresh.pair
#print axioms Fresh.cost
#print axioms Fresh.blocked
end LangtonsAnt.Pigment.Sluice
