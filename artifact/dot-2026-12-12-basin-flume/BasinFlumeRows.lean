import BasinFlumeBlack

/-!
# Observed runs and their time-stamped rows

At this stage all peaks are before n+2, not just somewhere
in the orbit. A separate tick is reserved for their successors.
-/
namespace LangtonsAnt.Basin.Flume
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x y z A B C r : Int} {i j t k m n : Nat}

def observed (s : State) (q : Bool) (r : Int) (n : Nat) (x : Int) :=
  ∃ i, i<n ∧ Touch s q x (r-x) i

structure Strip (s : State) (q : Bool) (x r : Int) (m n : Nat) : Prop where
  shelf : Shelf s q x (x+m) r n
  active : ∀ t, x≤t → t<x+m → observed s q r n t

def RowBy (s : State) (q : Bool) (x r : Int) (m n k : Nat) : Prop :=
  Credit k (fun i => i<n+2 ∧ x≤(run s i).pos.1 ∧ (run s i).pos.1<x+m ∧ rank s q i=r)

variable {a b : Nat}

theorem RowBy.concat (u : RowBy s q x r m n a) (v : RowBy s q (x+m) r k n b) :
    RowBy s q x r (m+k) n (a+b) :=
  Credit.join u v (fun _ h => by dsimp at h ⊢;omega)
    (fun _ h => by dsimp at h ⊢;omega) (fun _ h g => by omega)

theorem RowBy.span (u : ∀ t, x≤t → t<x+m → RowBy s q t r 1 n k) :
    RowBy s q x r m n (k*m) := by
  induction m with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    exact RowBy.concat (ih (fun t l h => u t l (by omega))) (u _ (by omega) (by omega))

theorem Strip.base (a : Strip s q x r m n) : RowBy s q x r m n m := by
  have h : RowBy s q x r m n (1*m) := by
    apply RowBy.span
    intro t l u
    obtain ⟨i,b,g⟩ := a.active t l u
    exact ⟨[i],by simp,rfl,fun _ e =>
      (List.mem_singleton.mp e).symm ▸ And.intro (by omega) (Jetty.point g (by omega))⟩
  simpa only [Nat.one_mul] using h

theorem pair (p : Turn s q x (r-x) i) (u : i<n) :
    RowBy s q (x+1) (r+2) 1 n 2 := by
  obtain ⟨a,b,_⟩ := Weir.return_loop p
  have := p.time
  refine ⟨[i-2,i+2],by simp;omega,rfl,?_⟩
  intro t e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl
  · exact ⟨by omega,Jetty.point a (by omega)⟩
  exact ⟨by omega,Jetty.point b (by omega)⟩

theorem three (p : Turn s q x (r-x) i) (u : i<n) (g : Additional s q x (r-x) i n) :
    RowBy s q (x+1) (r+2) 1 n 3 := by
  obtain ⟨a,b,_⟩ := Weir.return_loop p
  obtain ⟨j,h,v,w,t⟩ := g
  have := p.time
  refine ⟨[j,i-2,i+2],by simp [v,w];omega,rfl,?_⟩
  intro k e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact ⟨h,Jetty.point t (by omega)⟩
  · exact ⟨by omega,Jetty.point a (by omega)⟩
  exact ⟨by omega,Jetty.point b (by omega)⟩

end LangtonsAnt.Basin.Flume
