import BasinBuoyReport

/-!
# Separate the endpoint columns of the four-rank halo

On ranks r through r+2 credit only columns A…B. On rank r+3
credit only columns A+1…B+1. Thus two blocks [A,B) and [C,D)
with B<C have disjoint credits, even if C=B+1.
-/
namespace LangtonsAnt.Basin.Quay
open Grid Gulf Pier Jetty Buoy

def Fence (s : State) (q : Bool) (A B r : Int) (i : Nat) : Prop :=
  (A≤(run s i).pos.1 ∧ (run s i).pos.1≤B ∧ r≤rank s q i ∧ rank s q i≤r+2) ∨
  (A+1≤(run s i).pos.1 ∧ (run s i).pos.1≤B+1 ∧ rank s q i=r+3)

variable {s : State} {q : Bool} {x A B C D r : Int} {i j m n : Nat}

theorem Fence.extend (u : Fence s q A B r i) (l : C≤A) (h : B≤D) : Fence s q C D r i := by
  unfold Fence at u ⊢;omega

theorem Fence.separate (u : Fence s q A B r i) (v : Fence s q C D r i) (h : B<C) : False := by
  unfold Fence at u v;omega

theorem Fence.ends (u : Fence s q A B r i) :
    ((run s i).pos.1=A → rank s q i≤r+2) ∧ ((run s i).pos.1=B+1 → rank s q i=r+3) := by
  unfold Fence at u;omega

theorem neighbor (a : Chain s q x r m) (e : EvenLayer s q x r m i) (d : Next s q i j) :
    OddLayer s q x r m j ∧ Fence s q x (x+m) r j := by
  have v := a.adjacent e d
  refine ⟨v,?_⟩
  unfold OddLayer at v
  unfold EvenLayer at e
  unfold Next at d
  unfold Fence
  omega

theorem halo (a : Line s q x r m) (h : 1≤m) (p : Row s q (x+1) (r+2) m n) :
    Credit (m+n+(m+n+1)) (Fence s q x (x+m) r) := by
  have even := a.even p
  have nz (t) (e : EvenLayer s q x r m t) : 0<t := by
    apply Nat.pos_of_ne_zero
    intro ht
    subst t
    unfold EvenLayer at e
    rw [run_zero] at e
    have := a.chain.start
    omega
  have odd : Credit (m+n+1) (fun i => OddLayer s q x r m i ∧ Fence s q x (x+m) r i) := by
    apply even.neighbors (by omega) nz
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

theorem line (a : Line s q x r m) (h : 1≤m) :
    Credit (price m) (Fence s q x (x+m) r) := by
  by_cases e : m=1
  · subst m
    exact halo a h a.single
  have p := halo a h (a.third (by omega))
  simp only [price,e,ite_false]
  rw [show 8*m-1=m+(3*m-1)+(m+(3*m-1)+1) by omega]
  exact p

end LangtonsAnt.Basin.Quay
