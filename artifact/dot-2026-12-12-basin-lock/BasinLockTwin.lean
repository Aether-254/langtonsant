import BasinLockTurn

/-!
# Both sides of a nonperiodic band

All times are measured from the chosen initial state. The two
fences use different sets of columns but disjoint rank intervals.
They are both contained in columns A−2 through B+1.
-/
namespace LangtonsAnt.Basin.Lock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Dam

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat} {P : Int → Prop}

variable {L H : Int}

def side (s : State) (q : Bool) (A B L H : Int) (i : Nat) :=
  Fence s q A B L i ∨ roof s q A B H i

theorem limits {i : Nat} (h : side s q A B L H i) :
    A-2≤(run s i).pos.1 ∧ (run s i).pos.1≤B+1 ∧
      (L≤rank s q i ∧ rank s q i≤L+3 ∨ H-3≤rank s q i ∧ rank s q i≤H) := by
  unfold side Fence roof at h;omega

noncomputable def walls (s : State) (q : Bool) (A B L H : Int) (n : Nat) :=
  amount s q A B L n + amount s q A B H n

noncomputable def bill (s : State) (q : Bool) (A B L H : Int) (n : Nat) :=
  debit s q A B L n + debit s q A B H n

theorem twin (a : Fresh s q A H) (e : A≤B) (w : L+7≤H)
    (u : ∀ i, L≤rank s q i ∧ rank s q i≤H) (n : Nat) :
    Credit (bill s q A B L H n) (side s q A B L H) := by
  have lo (i : Nat) := (u i).1
  have l : Rim s q A B L :=
    ⟨a.start,a.blank,e,fun _ _ _ => Delta.missing lo (by omega)⟩
  apply Credit.join (owed l n) (upper a e (fun i => (u i).2) n)
    (fun _ p => Or.inl p) (fun _ p => Or.inr p)
  intro i p v
  unfold Fence at p
  unfold roof at v
  omega

theorem ledger (s : State) (q : Bool) (A B L H : Int) (n : Nat) :
    8*walls s q A B L H n ≤ bill s q A B L H n ∧
    9*walls s q A B L H n ≤ bill s q A B L H n + 8 ∧
    31*walls s q A B L H n ≤ 3*bill s q A B L H n + 6*(B-A).toNat+26 := by
  have l := floor (B-A).toNat (amount s q A B L n) 2
  have h := floor (B-A).toNat (amount s q A B H n) 2
  unfold walls bill debit
  omega

theorem consumed (w : L+7≤H) (u : ∀ i, L≤rank s q i ∧ rank s q i≤H) (n : Nat) :
    (events (side s q A B L H) n).length + Delta.center s q n L H ≤ n := by
  have l := Delta.partition (P:=n) w (fun i _ => u i)
  have sub : events (side s q A B L H) n ⊆
      Delta.phases s q n L 3 ++ Delta.phases s q n (H-3) 3 := by
    intro i h
    obtain ⟨p,b⟩ := mem.mp h
    have := limits b
    rw [List.mem_append,Delta.mem,Delta.mem]
    omega
  have d : (events (side s q A B L H) n).Nodup := List.nodup_range.sublist List.filter_sublist
  have c := d.length_le_of_subset sub
  rw [List.length_append] at c
  omega

end LangtonsAnt.Basin.Lock
