import BasinJettyLayers

/-!
# An extra rank at the long side and one exterior column

The low and high rows have equal parity. Every credited visit
has a successor of opposite parity, and even the earliest has a
predecessor. The low rim excludes the downward escape, so all
these new visits remain in the enlarged box.
-/
namespace LangtonsAnt.Basin.Jetty
open Grid Gulf

def Next (s : State) (q : Bool) (i j : Nat) : Prop :=
  (rank s q j=rank s q i+1 ∧ (run s i).pos.1≤(run s j).pos.1 ∧
    (run s j).pos.1≤(run s i).pos.1+1) ∨
  (rank s q j=rank s q i-1 ∧ (run s i).pos.1-1≤(run s j).pos.1 ∧
    (run s j).pos.1≤(run s i).pos.1)

def OddLayer (s : State) (q : Bool) (x r : Int) (m i : Nat) : Prop :=
  x≤(run s i).pos.1 ∧ (run s i).pos.1≤x+m+1 ∧
    (rank s q i=r+1 ∨ rank s q i=r+3)

variable {s : State} {q : Bool} {x r : Int} {m n i j : Nat} {P Q : Nat → Prop}

theorem next (s : State) (q : Bool) (i : Nat) : Next s q i (i+1) := by
  unfold Next rank height
  rw [run_succ,step]
  dsimp only
  cases q <;> cases turn ((run s i).board (run s i).pos) (run s i).dir <;>
    simp [move,sign] <;> omega

theorem Next.symm (h : Next s q i j) : Next s q j i := by
  unfold Next at h ⊢
  omega

theorem Chain.adjacent (a : Chain s q x r m) (e : EvenLayer s q x r m i)
    (d : Next s q i j) : OddLayer s q x r m j := by
  unfold EvenLayer at e
  unfold Next at d
  have h : rank s q j≠r-1 := by
    intro hz
    obtain ⟨t,z,ht,hu,hv⟩ := at_time s q j
    apply a.rim t (by omega) (by omega)
    rwa [show r-t-1=z by omega]
  unfold OddLayer
  omega

theorem Credit.occupied (h : Credit n P) (hu : 0<n) : ∃ i, P i := by
  obtain ⟨u,_,hl,hp⟩ := h
  cases u with
  | nil => simp at hl;omega
  | cons a l => exact ⟨a,hp _ (by simp)⟩

theorem Credit.neighbors (h : Credit n P) (hn : 0<n)
    (hs : ∀ i, P i → 0<i)
    (hp : ∀ i, P i → Q (i-1)) (hq : ∀ i, P i → Q (i+1)) :
    Credit (n+1) Q := by
  obtain ⟨i,hi,hm⟩ := exists_first_nat P (h.occupied hn)
  obtain ⟨v,hv,lv,pv⟩ := h
  have ho := hs i hi
  refine ⟨(i-1)::v.map Nat.succ,List.nodup_cons.mpr ⟨?_,?_⟩,by simp [lv],?_⟩
  · intro hh
    obtain ⟨j,hj,hj'⟩ := List.mem_map.mp hh
    exact hm j (by omega) (pv _ hj)
  · exact List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) hv
  intro a ha
  rcases List.mem_cons.mp ha with rfl|b
  · exact hp _ hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
  exact hq _ (pv _ hj)

theorem Chain.odd (a : Chain s q x r m) (h : 2≤m) :
    Credit (4*m-1) (OddLayer s q x r m) := by
  rw [show 4*m-1=4*m-2+1 by omega]
  have pos (i) (p : EvenLayer s q x r m i) : 0<i := by
    apply Nat.pos_of_ne_zero
    intro u;subst i
    unfold EvenLayer at p
    rw [run_zero] at p
    have := a.start
    omega
  apply (a.even h).neighbors (by omega) pos
  · intro i p
    apply a.adjacent p
    have d := (next s q (i-1)).symm
    have := pos i p
    rwa [show i-1+1=i by omega] at d
  exact fun i p => a.adjacent p (next _ _ _)

theorem Chain.box (a : Chain s q x r m) (h : 2≤m) :
    Credit (8*m-3) (Box s q x r (m+1) 3) := by
  rw [show 8*m-3=4*m-2+(4*m-1) by omega]
  apply Credit.join (a.even h) (a.odd h)
  · intro i p;unfold EvenLayer at p;unfold Box;omega
  · intro i p;unfold OddLayer at p;unfold Box;omega
  intro i p u
  unfold EvenLayer at p
  unfold OddLayer at u
  omega

end LangtonsAnt.Basin.Jetty
