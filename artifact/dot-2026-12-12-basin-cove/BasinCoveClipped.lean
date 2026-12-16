import BasinCoveSpare

/-!
# A full charge even for clipped runs

Record a neighbor of an eligible event only if the eligible
event is still recoverable from that time. This makes all the
selected predecessor and successor times disjoint from every
spare time. Thus the endpoint argument is valid without any
choice about which visits originally earned the even credit.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {x r : Int} {m n k : Nat}

theorem charged (a : Run s q x r m) (p : Credit n (EvenLayer s q x r m)) (hn : 1≤n)
    (rest : Credit k (Spare s q x r m)) :
    Credit (n+(n+1+k)) (Fence s q x (x+m) r) := by
  have nz (t) (e : EvenLayer s q x r m t) : 0<t := by
    apply Nat.pos_of_ne_zero
    intro ht
    subst t
    unfold EvenLayer at e
    rw [run_zero] at e
    have := a.rim.start
    omega
  have near : Credit (n+1) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i ∧
      (EvenLayer s q x r m (i-1) ∨ EvenLayer s q x r m (i+1))) := by
    apply p.neighbors (by omega) nz
    · intro t e
      have := nz t e
      have d := (Jetty.next s q (t-1)).symm
      rw [show t-1+1=t by omega] at d
      obtain ⟨b,c⟩ := neighbor a.chain e d
      exact ⟨b,c,.inr (by rwa [show t-1+1=t by omega])⟩
    intro t e
    obtain ⟨b,c⟩ := neighbor a.chain e (Jetty.next _ _ _)
    exact ⟨b,c,.inl e⟩
  have odd : Credit (n+1+k) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply Credit.join near rest (fun _ u => ⟨u.1,u.2.1⟩) (fun _ u => ⟨u.1,u.2.1⟩)
    exact fun _ u v => u.2.2.elim v.2.2.1 v.2.2.2
  apply Credit.join p odd
  · intro t e;unfold EvenLayer at e;unfold Fence;omega
  · exact fun _ u => u.2
  intro t u v
  have z := v.1
  unfold EvenLayer at u
  unfold OddLayer at z
  omega

theorem clipped (a : Run s q x r m) (h : 2≤m) (g : ∃ i, Spare s q x r m i) :
    Credit (8*m) (Fence s q x (x+m) r) := by
  obtain ⟨i,hi⟩ := g
  have rest : Credit 1 (Spare s q x r m) :=
    ⟨[i],by simp,rfl,fun _ e => by rw [List.mem_singleton.mp e];exact hi⟩
  have p : Credit (4*m-1) (EvenLayer s q x r m) := by
    rw [show 4*m-1=m+(3*m-1) by omega]
    apply Credit.join a.chain.first (a.high h)
    · exact fun _ e => .inl e
    · exact fun _ e => .inr ⟨e.1,by omega,e.2.2⟩
    intro i u v
    omega
  rw [show 8*m=4*m-1+(4*m-1+1+1) by omega]
  exact charged a p (by omega) rest

theorem price_run (a : Run s q x r m) (h : 1≤m) :
    Credit (8*m) (Fence s q x (x+m) r) := by
  by_cases e : m=1
  · subst m
    obtain ⟨n,hn,p⟩ := a.single
    exact cut p hn
  by_cases w : At s q (x-1) (r-(x-1))
  · exact clipped a (by omega) (west a w)
  by_cases b : At s q (x+m) (r-(x+m))
  · exact clipped a (by omega) (east a b)
  exact run_price ⟨a.chain,w,b,a.rim.empty _ (by omega) (by omega),
    a.rim.empty _ (by omega) (by omega)⟩ h

end LangtonsAnt.Basin.Cove
