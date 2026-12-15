import ReserveFiber

/-!
# The entire range of exact costs of a given complete read stream

The amount by which its minimal cost can be increased is exactly
the size of a finite collection of distinct unqueried sites.
-/
namespace LangtonsAnt.Pigment.Reserve
open Strata Ledger
set_option maxHeartbeats 0
variable {f g : FiniteState} {s : State} {n k m C : Nat}

theorem missing (v : Covered f n) (d : f.black.Nodup) (u : g.black.Nodup)
    (a : g.pos=f.pos) (b : g.dir=f.dir) (h : trace g=trace f)
    (w : g.black.length=f.black.length+k) : Room f.toState k := by
  let ps := g.black.filter fun p => decide (p∉f.black)
  obtain ⟨inside,r⟩ := (fiber a b v).mp h
  have mem : ∀ p, p∈ps ↔ p∈g.black ∧ p∉f.black := by
    intro p
    simp only [ps,List.mem_filter,decide_eq_true_eq]
  have avoids : ∀ p∈ps, Unseen f.toState p := by
    intro p e
    obtain ⟨a,b⟩ := (mem p).mp e
    exact r p a b
  have dedup : ps.Nodup := u.filter _
  refine ⟨ps,dedup,?_,avoids⟩
  have one : f.black++ps ⊆ g.black := by
    intro p e
    rcases List.mem_append.mp e with t|t
    · exact inside t
    exact ((mem p).mp t).1
  have two : g.black ⊆ f.black++ps := by
    intro p e
    apply List.mem_append.mpr
    by_cases z : p∈f.black
    · exact Or.inl z
    exact Or.inr ((mem p).mpr ⟨e,z⟩)
  have len := Nat.le_antisymm
    ((different v d dedup avoids).length_le_of_subset one) (u.length_le_of_subset two)
  rw [List.length_append,w] at len
  exact Nat.add_left_cancel len

theorem exact_iff (a : frame f) (v : Covered f n) (d : f.black.Nodup) :
    Exact (f.black.length+k) (trace f) ↔ Room f.toState k := by
  constructor
  · rintro ⟨g,b,u,w,h⟩
    exact missing v d u (b.1.trans a.1.symm) (b.2.trans a.2.symm) h w
  rintro ⟨ps,u,e,r⟩
  let g : FiniteState := ⟨f.black++ps,f.pos,f.dir⟩
  refine ⟨g,a,different v d u r,by simp only [g,List.length_append,e],?_⟩
  apply (fiber (g:=g) (f:=f) rfl rfl v).mpr
  refine ⟨fun _ h => List.mem_append.mpr (.inl h),?_⟩
  intro p h b
  exact r p ((List.mem_append.mp h).resolve_left b)

theorem smaller (h : Room s m) (u : k≤m) : Room s k := by
  obtain ⟨ps,d,e,r⟩ := h
  exact ⟨ps.take k,d.sublist (List.take_sublist ..),by simp [e,Nat.min_eq_left u],
    fun _ a => r _ (List.mem_of_mem_take a)⟩

theorem all_sizes : Infinite s ↔ ∀ k, Room s k := by
  constructor
  · intro h k
    induction k with
    | zero => exact ⟨[],by simp,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨ps,d,e,r⟩ := ih
      obtain ⟨p,b,v⟩ := h ps
      refine ⟨p::ps,List.nodup_cons.mpr ⟨b,d⟩,by simp [e],?_⟩
      intro q a
      rcases List.mem_cons.mp a with rfl|a
      · exact v
      exact r q a
  intro h xs
  obtain ⟨ps,d,e,r⟩ := h (xs.length+1)
  apply Classical.byContradiction
  intro g
  have sub : ps⊆xs := by
    intro p m
    exact Classical.byContradiction (fun a => g ⟨p,a,r p m⟩)
  have := d.length_le_of_subset sub
  omega

#print axioms missing
#print axioms exact_iff
#print axioms smaller
#print axioms all_sizes
end LangtonsAnt.Pigment.Reserve
