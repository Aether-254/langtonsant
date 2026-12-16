import BasinCoveGap

/-!
# The two extra predecessors stay inside the original fence

All selected even times are in the low or high row. The west
start enforces positivity. Each selected successor and both
extra predecessors are on the other parity, and each is a
legal Quay neighbor. No halo is enlarged.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Cone Cape Pier Jetty Buoy Quay

variable {s : State} {q : Bool} {x r : Int} {m n : Nat}

theorem stretch (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+(m+n+2)) (Fence s q x (x+m) r) := by
  have even := a.even p
  obtain ⟨t,g⟩ := select a h
  have nz (t) (e : EvenLayer s q x r m t) : 0<t := by
    apply Nat.pos_of_ne_zero
    intro ht
    subst t
    unfold EvenLayer at e
    rw [run_zero] at e
    have := a.chain.start
    omega
  have odd : Credit (m+n+2) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply both even g.gap nz
    · intro t e
      apply neighbor a.chain e
      have := nz t e
      have d := (Jetty.next s q (t-1)).symm
      rwa [show t-1+1=t by omega] at d
    exact fun _ e => neighbor a.chain e (Jetty.next _ _ _)
  apply Credit.join even odd
  · intro t e;unfold EvenLayer at e;unfold Fence;omega
  · exact fun _ u => u.2
  intro t u v
  have z := v.1
  unfold EvenLayer at u
  unfold OddLayer at z
  omega

theorem single (u : Line s q x r 1) : Credit 10 (Fence s q x (x+1) r) :=
  stretch u (by decide) u.single

theorem large (u : Line s q x r m) (h : 2≤m) : Credit (8*m) (Fence s q x (x+m) r) := by
  have v := stretch u (by omega) (u.third h)
  rwa [show m+(3*m-1)+(m+(3*m-1)+2)=8*m by omega] at v

theorem cut {P : Nat → Prop} (c : Credit n P) (h : m≤n) : Credit m P := by
  obtain ⟨l,u,v,w⟩ := c
  exact ⟨_,u.sublist (List.take_sublist m l),List.length_take_of_le (by omega),
    fun _ p => w _ (List.mem_of_mem_take p)⟩

theorem run_price (u : Line s q x r m) (h : 1≤m) : Credit (8*m) (Fence s q x (x+m) r) := by
  by_cases e : m=1
  · subst m;exact cut (single u) (by decide)
  exact large u (by omega)

end LangtonsAnt.Basin.Cove
