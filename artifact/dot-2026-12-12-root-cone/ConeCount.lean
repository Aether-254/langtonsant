import PatchCloud

/-!
# Counting a directed cone and the two bounding rays

Counts include repetitions. Advancing along a ray consumes one site;
inside a cone it also consumes the unused child whenever that child is
in the patch.
-/

namespace LangtonsAnt.RangePower.Root.Cone
noncomputable section
open scoped Classical

def count (A : List Point) (P : Point → Prop) :=
  (A.filter (fun z => decide (P z))).length

def push (a : Bool) (p : Point) : Point :=
  if a then (p.1+1,p.2) else (p.1,p.2+1)

def closed (p z : Point) : Prop := p.1≤z.1 ∧ p.2≤z.2

def strict (p z : Point) : Prop := p.1<z.1 ∧ p.2<z.2

def ray (a : Bool) (p z : Point) : Prop :=
  closed p z ∧ if a then p.2=z.2 else p.1=z.1

def rays (A : List Point) (p : Point) :=
  count A (ray true (push true p)) + count A (ray false (push false p))

variable {A : List Point} {p q : Point} {P Q R : Point → Prop}

theorem cons (z : Point) (xs : List Point) (f : Point → Prop) :
    count (z::xs) f = count xs f + if f z then 1 else 0 := by
  by_cases h : f z <;> simp [count,h]

theorem count_map (A : List Point) (T : Point → Point) (P : Point → Prop) :
    count (A.map T) P = count A (fun z => P (T z)) := by
  induction A with
  | nil => rfl
  | cons z xs ih => rw [List.map_cons,cons,cons,ih]

theorem disjoint (A : List Point) (hp : ∀ z, P z → R z) (hq : ∀ z, Q z → R z)
    (hne : ∀ z, P z → ¬Q z) : count A P + count A Q ≤ count A R := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rw [cons,cons,cons]
    by_cases hz : P z
    · rw [ite_eq_left hz,ite_eq_right (hne _ hz),ite_eq_left (hp _ hz)]
      omega
    by_cases hw : Q z
    · rw [ite_eq_right hz,ite_eq_left hw,ite_eq_left (hq _ hw)]
      omega
    rw [ite_eq_right hz,ite_eq_right hw]
    omega

theorem mono (A : List Point) (hp : ∀ z, P z → Q z) : count A P ≤ count A Q := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rw [cons,cons]
    by_cases hz : P z
    · rw [ite_eq_left hz,ite_eq_left (hp _ hz)]
      omega
    rw [ite_eq_right hz]
    omega

theorem one (h : p ∈ A) : 1 ≤ count A (fun z => z=p) := by
  induction A with
  | nil => simp at h
  | cons z xs ih =>
    rw [cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      omega

theorem cost (h : p ∈ A) (hp : R p) (hne : ¬P p) (hs : ∀ z, P z → R z) :
    count A P + 1 ≤ count A R := by
  have hh := disjoint (Q:=fun z => z=p) A hs
    (by intro z hz;subst z;exact hp) (by intro z hz he;subst z;exact hne hz)
  have := one h
  omega

theorem adjacent (a : Bool) (p : Point) : Patch.Adj p (push a p) := by
  cases a <;> simp [Patch.Adj,push] <;> omega

theorem single (a : Bool) (h : p ∈ A) :
    count A (closed (push a p)) + 1 ≤ count A (closed p) := by
  apply cost h
  · simp [closed]
  · cases a <;> simp [closed,push] <;> omega
  · intro z hz
    cases a <;> simp [closed,push] at hz ⊢ <;> omega

theorem double (a : Bool) (h : p ∈ A) (h' : push (!a) p ∈ A) :
    count A (closed (push a p)) + 2 ≤ count A (closed p) := by
  let R : Point → Prop := fun z => closed p z ∧ z≠p
  have hi : count A R + 1 ≤ count A (closed p) :=
    cost h (by simp [closed]) (by simp [R]) (fun _ hz => hz.1)
  have hj : count A (closed (push a p)) + 1 ≤ count A R := by
    apply cost h'
    · cases a <;> simp [R,closed,push,Prod.ext_iff] <;> omega
    · cases a <;> simp [closed,push] <;> omega
    · intro z hz
      cases a <;> simp [R,closed,push,Prod.ext_iff] at hz ⊢ <;> omega
  omega

theorem along (a : Bool) (h : p ∈ A) :
    count A (ray a (push a p)) + 1 ≤ count A (ray a p) := by
  apply cost h
  · cases a <;> simp [ray,closed]
  · cases a <;> simp [ray,closed,push] <;> omega
  · intro z hz
    cases a <;> simp [ray,closed,push] at hz ⊢ <;> omega

theorem inward (a : Bool) (p : Point) (A : List Point) :
    count A (closed (push (!a) (push a p))) ≤ count A (closed (push (!a) p)) := by
  apply mono
  intro z hz
  cases a <;> simp [closed,push] at hz ⊢ <;> omega

theorem enter (a : Bool) (p : Point) (A : List Point) :
    count A (closed (push (!a) (push a p))) ≤ count A (strict p) := by
  apply mono
  intro z hz
  cases a <;> simp [strict,closed,push] at hz ⊢ <;> omega

end
end LangtonsAnt.RangePower.Root.Cone
