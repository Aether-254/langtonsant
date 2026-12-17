import BasinLockTwin

/-!
# A return-or-budget law without translation or a last-visit premise

In an eventual band one may take s to be its onset state. A large
enough A works simultaneously for every B≥A and every prefix n.
The result counts distinct future query times, not distinct sites.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

variable {L H : Int} {n T : Nat}

def deficit (W N J n : Nat) :=
  max (8*N+J-n) (max (9*N+J-(n+8)) ((31*N+3*J+2-(3*n+6*W+26))/3))

theorem zero (W N J n : Nat) :
    deficit W N J n=0 ↔
      8*N+J≤n ∧ 9*N+J≤n+8 ∧ 31*N+3*J≤3*n+6*W+26 := by
  unfold deficit;omega

theorem repayment (a : Fresh s q A H) (e : A≤B) (w : L+7≤H)
    (u : ∀ i, L≤rank s q i ∧ rank s q i≤H) (n : Nat) :
    Credit (bill s q A B L H n - (events (side s q A B L H) n).length)
      (fun i => n≤i ∧ side s q A B L H i) :=
  due (twin a e w u n) n

theorem demand (a : Fresh s q A H) (e : A≤B) (w : L+7≤H)
    (u : ∀ i, L≤rank s q i ∧ rank s q i≤H) (n : Nat) :
    Credit (deficit (B-A).toNat (walls s q A B L H n) (Delta.center s q n L H) n)
      (fun i => n≤i ∧ side s q A B L H i) := by
  have := ledger s q A B L H n
  have c := consumed (A:=A) (B:=B) w u n
  exact Cove.cut (repayment a e w u n) (by unfold deficit;omega)

theorem released (a : Fresh s q A H) (e : A≤B) (w : L+7≤H)
    (u : ∀ i, L≤rank s q i ∧ rank s q i≤H) (g : ∀ i, n≤i → B+1<(run s i).pos.1) :
    8*walls s q A B L H n + Delta.center s q n L H ≤ n ∧
    9*walls s q A B L H n + Delta.center s q n L H ≤ n+8 ∧
    31*walls s q A B L H n + 3*Delta.center s q n L H ≤ 3*n+6*(B-A).toNat+26 := by
  apply (zero _ _ _ _).mp
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨i,l,p⟩ := (demand a e w u n).occupied h
  have := limits p
  have := g i l
  omega

theorem physical (f : FiniteSupport s.board) (w : L+7≤H)
    (u : ∀ i, L≤rank (run s T) q i ∧ rank (run s T) q i≤H) :
    ∃ X : Int, ∀ A B : Int, X≤A → A≤B → ∀ n : Nat,
      Credit (deficit (B-A).toNat (walls (run s T) q A B L H n)
        (Delta.center (run s T) q n L H) n)
        (fun i => n≤i ∧ side (run s T) q A B L H i) := by
  obtain ⟨X,p⟩ := available (finiteSupport_run s f T) q H
  exact ⟨X,fun A _ l e => demand (p A l) e w u⟩

end LangtonsAnt.Basin.Lock
