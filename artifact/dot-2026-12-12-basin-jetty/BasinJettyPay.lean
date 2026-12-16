import BasinPierReport

/-!
# Disjoint witnesses for queried times

A credit counts distinct actual natural times, not distinct
points. Row credits record an exact signed rank and a half-open
column interval of natural length.
-/
namespace LangtonsAnt.Basin.Jetty
open Grid Gulf Pier

def Credit (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ u : List Nat, u.Nodup ∧ u.length=n ∧ ∀ i, i∈u → P i

def Row (s : State) (q : Bool) (x r : Int) (l n : Nat) : Prop :=
  Credit n (fun i => x≤(run s i).pos.1 ∧ (run s i).pos.1<x+l ∧ rank s q i=r)

variable {s : State} {q : Bool} {x y r : Int} {m n k l i : Nat}
  {P Q R : Nat → Prop}

theorem Credit.join (a : Credit m P) (b : Credit n Q) (p : ∀ i, P i → R i)
    (u : ∀ i, Q i → R i) (d : ∀ i, P i → Q i → False) : Credit (m+n) R := by
  obtain ⟨v,hv,lv,pv⟩ := a
  obtain ⟨w,hw,lw,pw⟩ := b
  refine ⟨v++w,List.nodup_append.mpr ⟨hv,hw,?_⟩,by simp [lv,lw],?_⟩
  · intro i hi j hj he
    subst j
    exact d i (pv i hi) (pw i hj)
  intro i hi
  exact (List.mem_append.mp hi).elim (fun a => p i (pv i a)) (fun b => u i (pw i b))

theorem Row.concat (a : Row s q x r k m) (b : Row s q (x+k) r l n) :
    Row s q x r (k+l) (m+n) :=
  Credit.join a b (fun _ h => by dsimp at h ⊢;omega)
    (fun _ h => by dsimp at h ⊢;omega) (fun _ h g => by omega)

theorem Row.repeat (a : ∀ t, x≤t → t<x+l → Row s q t r 1 n) :
    Row s q x r l (n*l) := by
  induction l with
  | zero =>
    refine ⟨[],by simp,by simp,by simp⟩
  | succ l ih =>
    rw [Nat.mul_succ]
    exact Row.concat (ih (fun t h g => a t h (by omega)))
      (a (x+l) (by omega) (by omega))

theorem point (h : Touch s q x y i) (e : x+y=r) :
    x≤(run s i).pos.1 ∧ (run s i).pos.1<x+(1 : Nat) ∧ rank s q i=r := by
  unfold Touch at h
  simp only [rank,height,h,sign_twice]
  omega

theorem one (hp : At s q x y) (e : x+y=r) : Row s q x r 1 1 := by
  obtain ⟨i,hi⟩ := hp
  refine ⟨[i],by simp,rfl,?_⟩
  intro n hn
  rw [List.mem_singleton.mp hn]
  exact point hi e

theorem two (hp : Twice s q x y) (e : x+y=r) : Row s q x r 1 2 := by
  obtain ⟨i,j,h,hi,hj⟩ := hp
  refine ⟨[i,j],by simp [h],rfl,?_⟩
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact point hi e
  exact point hj e

theorem three (hp : Thrice s q x y) (e : x+y=r) : Row s q x r 1 3 := by
  obtain ⟨i,j,k,a,b,c,hi,hj,hk⟩ := hp
  refine ⟨[i,j,k],by simp [a,b,c],rfl,?_⟩
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact point hi e
  · exact point hj e
  exact point hk e

end LangtonsAnt.Basin.Jetty
