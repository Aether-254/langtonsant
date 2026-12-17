import BasinHeadgateDemand

/-!
# A directed junction supplies a demand and three opposite exits

When the first white is the central low's outgoing junction,
it is genuinely the first query there. The second white, strictly
between the two black queries, must use the opposite low port.
All three events take the incident edge from the neighboring peak.
-/
namespace LangtonsAnt.Basin.Headgate
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove
open Weir Levee Sluice

variable {s : State} {q : Bool} {r x y z w : Int} {m n d u i j k t : Nat}

def Tied (s : State) (q : Bool) (r w : Int) (n : Nat) :=
  Credit n (fun i => Touch s q (w+1) (r-w+1) i ∧ Via s q w (r-w) q i)

theorem middle (h : Station s q x y) (e : Levee.Order s q x y i k j) :
    ∃ n, k<n ∧ n<j ∧ Pier.Hit s q x y n false ∧
      (South s q x y i → North s q x y n) ∧ (West s q x y i → Right s q x y n) := by
  obtain ⟨n,l,v,t⟩ := e.middle.between e.late e.more
  have := e.less
  refine ⟨n,l,v,t,?_,?_⟩
  · intro p
    rcases h.white t with ⟨s,_⟩|⟨w,_⟩
    · have := h.unique_south e.early t p s;omega
    exact w
  intro p
  rcases h.white t with ⟨_,w⟩|⟨_,s⟩
  · exact w
  have := h.unique_west e.early t p s;omega

theorem three {Q : Nat → Prop} (p : 0<k) (l : k<n) (v : n<j)
    (a : Q (k-1)) (b : Q (n-1)) (c : Q (j-1)) : Credit 3 Q := by
  refine ⟨[k-1,n-1,j-1],by simp;omega,rfl,?_⟩
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem east (a : Tip s false z (r-z)) (d : East s false z (r-z)) :
    Demand s false r z ∧ Tied s false r (z-1) 3 := by
  obtain ⟨i,k,j,e,b,_⟩ := d
  have h := a.limits.1
  have hi := e.early.here.pos h.side
  refine ⟨demand a (a.turn b) ?_,?_⟩
  · intro n p
    change (run s n).pos=(run s (i-1+1)).pos at p
    change i-1+1≤n
    rw [show i-1+1=i by omega] at p ⊢
    exact e.first h (p.trans e.early.here)
  obtain ⟨n,l,v,t,g,_⟩ := middle h e
  have leg (u) (p : 0<u) (w : Touch s false z (r-z+1) u)
      (q : North s false z (r-z) u) :
      Touch s false (z-1+1) (r-(z-1)+1) (u-1) ∧ Via s false (z-1) (r-(z-1)) false (u-1) := by
    rw [show z-1+1=z by omega,show r-(z-1)+1=r-z+2 by omega]
    refine ⟨q,?_⟩
    change Touch s false (z-1+1) (r-(z-1)) (u-1+1)
    rwa [show z-1+1=z by omega,show r-(z-1)=r-z+1 by omega,show u-1+1=u by omega]
  have := e.less
  exact three (by omega : 0<k) l v
    (leg _ (by omega) e.middle.here (h.black e.middle).1)
    (leg _ (by omega) t.here (g b))
    (leg _ (by omega) e.late.here (h.black e.late).1)

theorem west (a : Tip s true z (r-z)) (d : Westward s true (z+1) (r-z-1)) :
    Demand s true r z ∧ Tied s true r (z+1) 3 := by
  obtain ⟨i,k,j,e,_,b⟩ := d
  have h := a.limits.2
  have hi := e.early.here.pos h.side
  have p := b
  unfold West at p
  rw [show z+1-1=z by omega,show r-z-1+1=r-z by omega] at p
  refine ⟨demand a (a.turn p) ?_,?_⟩
  · intro n t
    change (run s n).pos=(run s (i-1+1)).pos at t
    change i-1+1≤n
    rw [show i-1+1=i by omega] at t ⊢
    exact e.first h (t.trans e.early.here)
  obtain ⟨n,l,v,t,_,g⟩ := middle h e
  have arm (u) (p : 0<u) (w : Touch s true (z+1) (r-z-1+1) u)
      (q : Right s true (z+1) (r-z-1) u) :
      Touch s true (z+1+1) (r-(z+1)+1) (u-1) ∧ Via s true (z+1) (r-(z+1)) true (u-1) := by
    rw [show r-(z+1)=r-z-1 by omega]
    refine ⟨q,?_⟩
    change Touch s true (z+1) (r-z-1+1) (u-1+1)
    rwa [show u-1+1=u by omega]
  have := e.less
  exact three (by omega : 0<k) l v
    (arm _ (by omega) e.middle.here (h.black e.middle).2)
    (arm _ (by omega) t.here (g b))
    (arm _ (by omega) e.late.here (h.black e.late).2)

end LangtonsAnt.Basin.Headgate
