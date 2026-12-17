import BasinWeirCost

/-!
# Counting disjoint three-column groups on the high rank

The one bonus query per three consecutive sites is applied
on disjoint intervals. A one- or two-site remainder uses only
its baseline, so there is no double charge at a shared site.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {x r t : Int} {m n p v w : Nat}

theorem glue (a : Row s q (t+1) r 1 p) (b : Row s q (t+1+1) r 1 v)
    (c : Row s q (t+2+1) r 1 w) :
    Row s q (t+1) r 3 (p+v+w) := by
  rw [show t+2+1=t+1+((1+1:Nat):Int) by omega] at c
  exact Row.concat (Row.concat a b) c

theorem group (a : Run s q x r m) (l : x≤t) (u : t+3≤x+m) :
    Row s q (t+1) (r+2) 3 (cost (weak q x m) t 3) := by
  let z := weak q x m
  have p := baseline a (t:=t) (by omega) l (by omega)
  have b := baseline a (t:=t+1) (by omega) (by omega) (by omega)
  have c := baseline a (t:=t+2) (by omega) (by omega) (by omega)
  rw [triple_cost]
  rcases block a l u with h|h|h
  · have v := glue (bonus h z) b c
    rwa [show cost z t 1+1+cost z (t+1) 1+cost z (t+2) 1=
      cost z t 1+cost z (t+1) 1+cost z (t+2) 1+1 by omega] at v
  · have v := glue p (bonus h z) c
    dsimp only [z] at v
    rwa [show cost (weak q x m) t 1+(cost (weak q x m) (t+1) 1+1)+cost (weak q x m) (t+2) 1=
      cost (weak q x m) t 1+cost (weak q x m) (t+1) 1+cost (weak q x m) (t+2) 1+1 by omega] at v
  have d := glue p b (bonus h z)
  rwa [←Nat.add_assoc _ _ 1] at d

theorem group_all (a : Run s q x r m) (h : 2≤m) (l : x≤t) (u : t+n≤x+m) :
    Row s q (t+1) (r+2) n (cost (weak q x m) t n) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    by_cases zero : n=0
    · subst n
      exact ⟨[],by simp,by simp [cost],by simp⟩
    by_cases one : n=1
    · subst n;exact baseline a h l (by omega)
    by_cases two : n=2
    · subst n
      rw [two_cost]
      exact Row.concat (baseline a h l (by omega)) (baseline a h (t:=t+1) (by omega) (by omega))
    have p := group a l (by omega)
    have v := ih (n-3) (by omega) (t:=t+3) (by omega) (by omega)
    rw [show t+3+1=t+1+((3:Nat):Int) by omega] at v
    have d := Row.concat p v
    have e := add_three (weak q x m) t (n-3)
    rw [←e,show 3+(n-3)=n by omega] at d
    exact d

theorem high (a : Run s q x r m) (h : 2≤m) :
    Row s q (x+1) (r+2) m (3*m + m/3 - 1) := by
  have v := group_all a h (t:=x) (n:=m) (by omega) (by omega)
  have e : x≤weak q x m ∧ weak q x m<x+m := by unfold weak;split <;> omega
  simpa only [cost,ite_eq_left e] using v

end LangtonsAnt.Basin.Weir
