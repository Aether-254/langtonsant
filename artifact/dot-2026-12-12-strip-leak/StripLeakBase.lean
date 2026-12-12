import StripFiveBound

/-!
# Robust five-column prices

Keep the central five-column pricing rule, but allow arbitrary visits
outside. A crossing in another column is assigned a proxy of the same
parity. Such a proxy need not represent a legal five-column move; we
pay separately for every two-step row update touching the exterior.
-/

namespace LangtonsAnt.StripFive.Leak

open StripFour (cross north move_y heading_step moves_horizontally)
open Slot

def inside (X x : Int) : Prop := X≤x ∧ x≤X+4

instance (X x : Int) : Decidable (inside X x) := by unfold inside; infer_instance

def mark (X x : Int) : Slot :=
  if inside X x then label X x else if (x-X)%2=1 then c1 else c0

def whereAt (X Y : Int) (s : State) : Place :=
  if s.pos.2<Y then .below else if Y<s.pos.2 then .above
  else .here (north s.dir) (mark X s.pos.1)

def tape (X Y : Int) (s : State) : Nat → List Slot
  | 0 => []
  | n+1 =>
    let w := tape X Y (step s) n
    if cross Y s.pos.2 (step s).pos.2 then mark X s.pos.1 :: w else w

/-- Count outside positions among the n queried ones, using a row filter. -/
def debit (X : Int) (f : Int → Bool) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => debit X f (step s) n +
      if f s.pos.2=true ∧ ¬inside X s.pos.1 then 1 else 0

def tax (X Y : Int) : State → Nat → Nat := debit X (fun y => decide (y=Y))

def above (X Y : Int) : State → Nat → Nat := debit X (fun y => decide (Y≤y))

def outside (X : Int) : State → Nat → Nat := debit X (fun _ => true)

variable {X Y : Int} {s : State} {n : Nat}

theorem above_split (X Y : Int) (s : State) (n : Nat) :
    above X Y s n = tax X Y s n + above X (Y+1) s n := by
  unfold above tax
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [debit,debit,debit,ih]
    simp only [decide_eq_true_eq,inside]
    split <;> split <;> split <;> omega

theorem above_le (X Y : Int) (s : State) (n : Nat) :
    above X Y s n ≤ outside X s n := by
  unfold above outside
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [debit,debit]
    by_cases h : inside X s.pos.1 <;> simp [h] <;> (try split) <;> omega

theorem tax_same (h : s.pos.2≠Y) :
    tax X Y s (n+1)=tax X Y (step s) n := by
  simp [tax,debit,h]

theorem tax_hop (X Y : Int) (s : State) (n : Nat) (hy : s.pos.2=Y)
    (hd : s.dir.horizontal=false) :
    tax X Y (step (step s)) n ≤ tax X Y s (n+2) ∧
    (inside X s.pos.1 ∧ inside X (step s).pos.1 ∨
      tax X Y (step (step s)) n + 1 ≤ tax X Y s (n+2)) := by
  unfold tax
  have hh := moves_horizontally hd
  rw [debit,debit]
  simp only [hh,hy,decide_true,true_and,inside]
  split <;> split <;> omega

theorem mark_incoming (X : Int) (hy : s.pos.2=Y) (hd : s.dir.horizontal=false) :
    mark X s.pos.1 ∈ ports (phase X Y s) := by
  rw [mark]
  split
  · exact incoming (by assumption) hy hd
  have he : phase X Y s = decide ((s.pos.1-X)%2=1) := by
    simp [phase,axisParity,weight,hd,hy]
    omega
  rw [he]
  split <;> simp_all [ports]

theorem mark_outgoing (X : Int) (hy : s.pos.2=Y) (hd : s.dir.horizontal=true) :
    mark X s.pos.1 ∈ ports (!phase X Y s) := by
  rw [mark]
  split
  · exact outgoing (by assumption) hy hd
  have he : (!phase X Y s) = decide ((s.pos.1-X)%2=1) := by
    apply Bool.eq_iff_iff.mpr
    simp [phase,axisParity,weight,hd,hy]
    omega
  rw [he]
  split <;> simp_all [ports]

private theorem rise (t : State) (ht : t.dir.horizontal=true) :
    (step t).pos.2≠t.pos.2 := by
  cases hh : t.dir <;> cases hc : t.board t.pos <;>
    simp [step,hh,hc,Direction.horizontal,turn,Direction.left,Direction.right,move] at ht ⊢ <;> omega

theorem hop (X : Int) (n : Nat) (hy : s.pos.2=Y) (hd : s.dir.horizontal=false) :
    ∃ z : Hop,
      Row.read X Y (step (step s)) = z.row ∧
      mark X (step s).pos.1 = z.col ∧ z.col ∈ ports (!phase X Y s) ∧
      (step (step s)).pos.2 = (if z.up then Y+1 else Y-1) ∧
      tax X Y (step (step s)) n ≤ tax X Y s (n+2) ∧
      ((Row.read X Y s).hop (north s.dir) (mark X s.pos.1)=some z ∨
        tax X Y (step (step s)) n + 1 ≤ tax X Y s (n+2)) := by
  obtain ⟨ht,h⟩ := tax_hop X Y s n hy hd
  rcases h with ⟨h₀,h₁⟩|he
  · obtain ⟨z,hm,hr,hx,hc,hu⟩ := row_move (X:=X) h₀ h₁ hy hd
    rw [mark,ite_eq_left h₁,mark,ite_eq_left h₀]
    exact ⟨z,hr,hx,hc,hu,ht,Or.inl hm⟩
  have hd' : (step s).dir.horizontal=true := by rw [heading_step,hd]; rfl
  have hh := moves_horizontally hd
  have hc := mark_outgoing X (hh.trans hy) hd'
  rw [phase_step] at hc
  refine ⟨⟨Row.read X Y (step (step s)),decide ((step (step s)).pos.2=Y+1),
    mark X (step s).pos.1⟩,rfl,rfl,hc,?_,ht,Or.inr he⟩
  have hv := rise _ hd'
  have hm := move_y (step s)
  simp only [decide_eq_true_eq]
  split <;> omega

end LangtonsAnt.StripFive.Leak
