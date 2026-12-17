import SignSkipWait

/-!
# Large gaps pay for all but a prescribed small fraction

K controls the uncovered fraction. Taking gaps longer than 3KW
absorbs the short cluster next to each one. At most one long gap
can straddle b, and only its part in [b,t) is charged.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def Flood (s : State) (P R A K b a t : Nat) (xs : List Nat) :=
  ∃ ys, Pack s P R A b a t ys ∧ Avoids xs ys ∧
    pay b ys≤t-b ∧ K*(t-b-pay b ys)≤t-b

theorem squeeze {v e : Nat} (hv : v≤n)
    (hn : n≤B+v+W*(m+1)+(W+1)*e)
    (hm : 3*K*W*m≤v+3*K*W)
    (he : 3*K*(W+1)*e≤n)
    (hb : 3*(K*B+2*(K*W))≤n) : K*(n-v)≤n := by
  rw [Nat.mul_succ W] at hn
  have h₀ := Nat.mul_le_mul_left K hn
  simp only [Nat.mul_add] at h₀
  rw [Nat.mul_assoc 3 K W,Nat.mul_assoc 3,Nat.mul_assoc K W] at hm
  rw [Nat.mul_assoc 3 K (W+1),Nat.mul_assoc 3,Nat.mul_assoc K (W+1)] at he
  rw [Nat.mul_sub]
  omega

theorem heavy (h : Ready s P U W R (max A (3*K*W)) c) (hu : Start s c B)
    (ha : a≤b) (hx : Trace s a t xs)
    (ht : b+3*(K*B+2*(K*W))≤t)
    (he : 3*K*(W+1)*xs.length≤t-b) : Flood s P R A K b a t xs := by
  obtain ⟨ys,hy,hh,hp⟩ := charge h hu b hx
  have hv := hy.capacity
  rw [Nat.max_eq_left ha] at hp hv
  have hm := (hy.relax (Nat.le_max_right _ _)).count
  refine ⟨ys,hy.relax (Nat.le_max_left _ _),hh,hv,?_⟩
  apply squeeze hv _ hm he (by omega : 3*(K*B+2*(K*W))≤t-b)
  omega

theorem uniform (h : Stable s P) (hp : 0<P) (hc : Core s P U W) (R A K : Nat) :
    ∃ L, ∀ b t a xs, a≤b → b+L≤t → Trace s a t xs →
      3*K*(W+1)*xs.length≤t-b → Flood s P R A K b a t xs := by
  obtain ⟨c,hr⟩ := ready h hp hc R (max A (3*K*W))
  obtain ⟨B,hb⟩ := start s c
  exact ⟨3*(K*B+2*(K*W)),fun _ _ _ _ ha ht hx he => heavy hr hb ha hx ht he⟩

theorem all_short (h : Stable s P) (hp : 0<P) :
    ∃ W, ∀ R A K, ∃ L, ∀ b t a xs, a≤b → b+L≤t → Trace s a t xs →
      3*K*(W+1)*xs.length≤t-b → Flood s P R A K b a t xs := by
  obtain ⟨U,W,hc⟩ := core h hp
  exact ⟨W,uniform h hp hc⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
