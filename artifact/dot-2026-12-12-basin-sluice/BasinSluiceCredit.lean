import BasinCatchmentReport

/-!
# Odd queries outside the successor charge

An odd query is free for the present purpose if it lies in the
same fence but does not immediately follow any participating
low or peak query. It need not immediately precede one.
-/
namespace LangtonsAnt.Basin.Sluice
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Cove

variable {s : State} {q : Bool} {r x y z : Int} {m n d u i j k t : Nat}

def Bonus (s : State) (q : Bool) (x r : Int) (m i : Nat) : Prop :=
  OddLayer s q x r m i ∧ Fence s q x (x+m) r i ∧
    ∀ j, EvenLayer s q x r m j → j+1≠i

theorem length (a : Line s q x r m) (e : EvenLayer s q x r m i) : 2≤i := by
  have := a.chain.start
  have := (Delta.distance s i).2
  unfold EvenLayer at e
  omega

theorem prev (a : Line s q x r m) (e : EvenLayer s q x r m i) :
    OddLayer s q x r m (i-1) ∧ Fence s q x (x+m) r (i-1) := by
  have := length a e
  apply neighbor a.chain e
  have f := (Jetty.next s q (i-1)).symm
  rwa [show i-1+1=i by omega] at f

theorem start (a : Line s q x r m) (e : EvenLayer s q x r m i)
    (p : ¬EvenLayer s q x r m (i-2)) : Bonus s q x r m (i-1) := by
  have h := prev a e
  exact ⟨h.1,h.2,fun j t z => p (by rw [show i-2=j by omega];exact t)⟩

theorem triple (a : Bonus s q x r m i) (b : Bonus s q x r m j)
    (c : Bonus s q x r m k) (l : i≠j) (u : i≠k) (w : j≠k) :
    Credit 3 (Bonus s q x r m) := by
  refine ⟨[i,j,k],by simp [l,u,w],rfl,?_⟩
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem earn (a : Line s q x r m) (p : Row s q (x+1) (r+2) m n)
    (g : Credit 3 (Bonus s q x r m)) :
    Credit (m+n+(m+n+3)) (Fence s q x (x+m) r) := by
  have h := a.even p
  have pay : Credit (m+n) (fun i => ∃ j, EvenLayer s q x r m j ∧ j+1=i) := by
    obtain ⟨v,nd,l,w⟩ := h
    refine ⟨v.map Nat.succ,List.Pairwise.map Nat.succ (fun _ _ h e => h (Nat.succ.inj e)) nd,
      by simp [l],?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨j,w _ hj,rfl⟩
  have odd : Credit (m+n+3) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply Credit.join pay g
    · rintro i ⟨j,hj,rfl⟩
      exact neighbor a.chain hj (Jetty.next _ _ _)
    · exact fun i b => ⟨b.1,b.2.1⟩
    rintro i ⟨j,hj,rfl⟩ b
    exact b.2.2 j hj rfl
  apply Credit.join h odd
  · intro i e;unfold EvenLayer at e;unfold Fence;omega
  · exact fun _ v => v.2
  intro i u v
  have z := v.1
  unfold EvenLayer at u
  unfold OddLayer at z
  omega

end LangtonsAnt.Basin.Sluice
