import TilesSync

/-!
# Delaying additional coding marks past an arbitrary observation

Appending K ordinary tiles before the next selected tile places every
new marker to the left of the first K physically reachable columns.
-/
namespace LangtonsAnt.Pigment.Relay
open Tiles Ledger Fuse
set_option maxHeartbeats 0
variable {xs ys : List Bool} {k : Nat} {p : Point}

def delayAfter (xs : List Bool) (k : Nat) := xs ++ (List.replicate k false ++ [true])

theorem cost (xs : List Bool) (k : Nat) : (delayAfter xs k).count true=xs.count true+1 := by
  simp [delayAfter,List.count_append,List.count_replicate]

theorem reach (s : State) (k : Nat) :
    s.pos.1-(k:Int)≤(run s k).pos.1 ∧ (run s k).pos.1≤s.pos.1+(k:Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [run_succ]
    change _ ≤ (move (run s k).pos _).1 ∧ (move (run s k).pos _).1 ≤ _
    cases turn ((run s k).board (run s k).pos) (run s k).dir <;> simp [move] <;> omega

theorem farther (h : p∈cells (List.replicate k false ++ ys)) : p.1≤-4-2*(k:Int) := by
  induction k generalizing p with
  | zero => simpa using (far h).1
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,member] at h
    have a := ih (h.resolve_left (fun t => Bool.false_ne_true t.1))
    simp [subPoint,jump] at a
    omega

theorem behind (a : -4-2*(k:Int)<p.1) :
    p∈cells (xs++(List.replicate k false++ys)) ↔ p∈cells xs := by
  induction xs generalizing p with
  | nil =>
    rw [List.nil_append]
    exact ⟨fun h => (Int.not_le_of_gt a (farther h)).elim,fun h => by simp [cells] at h⟩
  | cons b xs ih =>
    rw [List.cons_append,member,member]
    exact or_congr_right (ih (p:=subPoint p (jump b)) (by cases b <;> simp [subPoint,jump] <;> omega))

theorem agrees (xs : List Bool) (k : Nat) :
    Same (initial (delayAfter xs k)).toState (initial xs).toState k := by
  apply (cylinder (s:=(initial (delayAfter xs k)).toState) (t:=(initial xs).toState) rfl rfl).mpr
  intro j l
  have a := (reach (initial xs).toState j).1
  change (0 : Int)-(j:Int)≤_ at a
  let p := (run (initial xs).toState j).pos
  have b : -4-2*(k:Int)<(subPoint p origin).1 := by
    simp [p,subPoint,origin];omega
  change decide (p∈(initial _).black) = decide (p∈(initial xs).black)
  apply decide_eq_decide.mpr
  change p∈(cells (pad (delayAfter xs k))).map (addPoint origin) ↔
    p∈(cells (pad xs)).map (addPoint origin)
  rw [mapped,mapped]
  exact behind (xs:=pad xs) (ys:=[true]) b

#print axioms cost
#print axioms reach
#print axioms agrees
end LangtonsAnt.Pigment.Relay
