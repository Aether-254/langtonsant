import RibbonWatch

/-!
# Checking a finite-support abstract record grammar

The finite representatives below are just bit words, not asserted
to be traces of ants. Taking a minimum over later same-parity marks
means that the list need not be sorted or duplicate-free.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def edge (i : Nat) : List Nat → Nat
  | [] => i+96
  | x::xs => if i<x ∧ x%2=i%2 then min x (edge i xs) else edge i xs

abbrev member (xs : List Nat) (i : Nat) : Prop := i ∈ xs

variable {l r x i : Nat} {xs : List Nat}

theorem edge_le (hr : r∈xs) (hl : l<r) (hp : l%2=r%2) : edge l xs≤r := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [edge]
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [hl,hp];omega
    have hh := ih hr
    split <;> omega

theorem le_edge (h : Hop (member xs) l r) : r≤edge l xs := by
  have hw := h.span
  suffices hh : ∀ ys : List Nat, ys ⊆ xs → r≤edge l ys from hh xs (by simp)
  intro ys
  induction ys with
  | nil => simp [edge];omega
  | cons x ys ih =>
    intro hy
    have hx : member xs x := hy (by simp)
    have hr := ih (fun _ hi => hy (List.mem_cons_of_mem _ hi))
    rw [edge]
    split
    · next he =>
        exact Nat.le_min.mpr ⟨Nat.le_of_not_gt (fun hh => h.clear x he.1 hh he.2 hx),hr⟩
    exact hr

theorem Hop.edge_eq (h : Hop (member xs) l r) : edge l xs=r :=
  Nat.le_antisymm (edge_le h.right h.lt h.parity) (le_edge h)

def validAt (xs : List Nat) (i : Nat) : Bool :=
  let j := edge i xs
  let k := edge j xs
  let m := edge k xs
  decide ((j-i≤94 → 6≤j-i ∧ (j-i)%4=2) ∧
    (j-i≤14 → k-j=10 ∨ 30≤k-j) ∧
    (j-i≤14 → k-j≤14 → 14<m-k))

def valid (xs : List Nat) := xs.all (validAt xs)

theorem valid_sound (h : valid xs=true) : Grammar (member xs) := by
  unfold valid at h
  have hh := List.all_eq_true.mp h
  simp only [validAt,decide_eq_true_eq] at hh
  constructor
  · intro l r ha
    have hf := hh l ha.left
    rw [ha.edge_eq] at hf
    exact hf.1 ha.span
  · intro l j r ha hb hw
    have hf := hh l ha.left
    rw [ha.edge_eq,hb.edge_eq] at hf
    exact hf.2.1 hw
  · intro l i j r ha hb hc hw hv
    have hf := hh l ha.left
    rw [ha.edge_eq,hb.edge_eq,hc.edge_eq] at hf
    exact hf.2.2 hw hv

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Hop.edge_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.valid_sound
