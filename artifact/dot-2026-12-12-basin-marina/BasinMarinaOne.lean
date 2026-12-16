import BasinMarinaCore

/-!
# The singleton bordering another contact

There are seven times in the first three ranks: one low, four on
the junctions and two high. The high site is not an exposed
upper corner, so it has an occupied neighbor on the fourth rank.
That rank is disjoint from the seven times, and its two possible
columns are exactly the allowed last row of the same fence.
-/
namespace LangtonsAnt.Basin.Marina
open Grid Gulf Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x r : Int} {m : Nat}

theorem extra (hs : s.pos.1<x+1) (k : Twice s q (x+1) (r-x+1)) :
    Credit 1 (fun i => x+1≤(run s i).pos.1 ∧ (run s i).pos.1≤x+2 ∧ rank s q i=r+3) := by
  have hit : ∃ i, x+1≤(run s i).pos.1 ∧ (run s i).pos.1≤x+2 ∧ rank s q i=r+3 := by
    rcases outer hs k with h|h
    · obtain ⟨i,u,v⟩ := at_rank h
      exact ⟨i,by omega,by omega,by omega⟩
    obtain ⟨i,u,v⟩ := at_rank h
    exact ⟨i,by omega,by omega,by omega⟩
  obtain ⟨i,hi⟩ := hit
  refine ⟨[i],by simp,rfl,?_⟩
  intro j hj
  rw [List.mem_singleton.mp hj]
  exact hi

theorem Run.eight (a : Run s q x r 1) (p : Neighbor s q x r) :
    Credit 8 (Fence s q x (x+1) r) := by
  obtain ⟨b,k⟩ := a.beside p
  have five : Credit 5 (Box s q x r 1 1) := by
    apply Credit.join a.chain.first b
    · intro i e;unfold Box;omega
    · intro i e;unfold Box;omega
    intro i e f
    omega
  have top : Row s q (x+1) (r+2) 1 2 := Jetty.two k (by omega)
  have seven : Credit 7 (Box s q x r 1 2) := by
    apply Credit.join five top
    · intro i e;unfold Box at e ⊢;omega
    · intro i e;unfold Box;omega
    intro i e f
    unfold Box at e;omega
  have := a.rim.start
  apply Credit.join seven (extra (by omega) k)
  · intro i e;unfold Box at e;unfold Fence;omega
  · intro i e;unfold Fence;omega
  intro i e f
  unfold Box at e;omega

theorem Run.single (a : Run s q x r 1) :
    ∃ n, 8≤n ∧ Credit n (Fence s q x (x+1) r) := by
  by_cases p : Neighbor s q x r
  · exact ⟨8,Nat.le_refl _,a.eight p⟩
  have h : Line s q x r 1 := ⟨a.chain,fun e => p (.inl e),fun e => p (.inr e),
    a.rim.empty _ (by omega) (by omega),a.rim.empty _ (by omega) (by omega)⟩
  exact ⟨9,by decide,line h (by decide)⟩

theorem Run.bill (a : Run s q x r m) (h : 1≤m) : Bill s q x (x+m) r := by
  let f : Nat → Int := fun i => x+i
  have roster : Roster s q x (x+m) r ((List.range m).map f) := by
    refine ⟨List.Pairwise.map f (fun i j h e => h (by unfold f at e;omega)) List.nodup_range,?_⟩
    intro t
    constructor
    · intro p
      obtain ⟨i,hi,u⟩ := List.mem_map.mp p
      unfold f at u
      have := List.mem_range.mp hi
      exact ⟨by omega,by omega,a.active _ (by omega) (by omega)⟩
    rintro ⟨l,u,_⟩
    exact List.mem_map.mpr ⟨(t-x).toNat,List.mem_range.mpr (by omega),by unfold f;omega⟩
  by_cases e : m=1
  · subst m
    obtain ⟨n,hn,p⟩ := a.single
    exact ⟨_,n,roster,by simp only [List.length_map,List.length_range];omega,p⟩
  exact ⟨_,8*m-1,roster,by simp only [List.length_map,List.length_range];omega,
    a.large (by omega)⟩

end LangtonsAnt.Basin.Marina
