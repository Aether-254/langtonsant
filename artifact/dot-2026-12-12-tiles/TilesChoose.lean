import Std

/-!
# Fixed-weight binary scripts

The Pascal recurrence for exact weight. With C independent blocks
of length r, choosing one bit in each gives at least r^C scripts,
here proved directly by telescoping the recurrence.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {n m C : Nat} {xs : List Bool}

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,c+1 => choose n (c+1)+choose n c

def fixed : Nat → Nat → List (List Bool)
  | 0,0 => [[]]
  | 0,_+1 => []
  | n+1,0 => (fixed n 0).map (false :: ·)
  | n+1,c+1 => (fixed n (c+1)).map (false :: ·) ++ (fixed n c).map (true :: ·)

theorem occurs : xs∈fixed m C ↔ xs.length=m ∧ xs.count true=C := by
  induction m generalizing xs C with
  | zero => cases C <;> cases xs <;> simp [fixed]
  | succ m ih =>
    cases C <;> cases xs with
    | nil => simp [fixed]
    | cons b xs => cases b <;> simp [fixed,ih]

theorem choose_count (n C : Nat) : (fixed n C).length=choose n C := by
  induction n generalizing C with
  | zero => cases C <;> rfl
  | succ n ih =>
    cases C <;> simp [fixed,ih,choose]

theorem free (n C : Nat) : (fixed n C).Nodup := by
  have one (b : Bool) (ys : List (List Bool)) (d : ys.Nodup) :
      (ys.map (b :: ·)).Nodup := by
    apply d.map
    intro x y a h
    exact a (List.cons.inj h).2
  induction n generalizing C with
  | zero => cases C <;> simp [fixed]
  | succ n ih =>
    cases C with
    | zero => rw [fixed];exact one _ _ (ih _)
    | succ c =>
      rw [fixed]
      refine List.nodup_append.mpr ⟨one _ _ (ih _),one _ _ (ih _),?_⟩
      intro x h y k e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
      cases e

theorem larger (h : n≤m) : choose n C≤choose m C := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    cases C with
    | zero => simp [choose]
    | succ c => rw [choose];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem stretch (n m C : Nat) : m*choose n C≤choose (n+m) (C+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,choose]
    exact Nat.add_le_add ih (larger (Nat.le_add_right n m))

theorem power (h : m*C≤n) : m^C≤choose n C := by
  apply Nat.le_trans _ (larger h)
  clear h
  induction C with
  | zero => simp [choose]
  | succ c ih =>
    rw [Nat.pow_succ,Nat.mul_comm,Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left m ih) (stretch _ _ _)

#print axioms occurs
#print axioms choose_count
#print axioms free
#print axioms power
end LangtonsAnt.Pigment.Tiles
