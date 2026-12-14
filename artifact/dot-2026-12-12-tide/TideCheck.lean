import TideFees
import TideDuo

/-!
# A partial-occupancy search with two spare labels

The only deficits left by the preceding fee inequality admit either
both labels from a matched pair or neither. The two spare labels are
always present. Each candidate order is split into the two paths.
-/
namespace LangtonsAnt.OddTransit.Tide
open Comet Comet.Node

def active (p q : Bool) : List Node :=
  (if p then [a,b] else []) ++ (if q then [c,d] else []) ++ [zeta,eta]

def splits (z : Mode) (lo hi : Bool) (xs : List Node) : Bool :=
  (List.range (xs.length+1)).all fun i => !dual z lo hi (xs.take i) (xs.drop i)

def scan (z : Mode) (lo hi : Bool) (pool xs : List Node) : Nat → Bool
  | 0 => splits z lo hi xs
  | n+1 => pool.all fun i => decide (i ∈ xs) || scan z lo hi pool (xs ++ [i]) n

def low (z : Mode) : Nat :=
  (if z.1 then 0 else 1) + (if z.2 then 0 else 1)

def pair (p : Bool) : Nat := if p then 2 else 0

def trial (z : Mode) (p q lo hi : Bool) : Bool :=
  let e := low z
  let f := 2-e
  if 26 ≤ Ray.fee e (pair p) lo + Ray.fee f (pair q) hi ∧
    fee e (pair p) lo + fee f (pair q) hi < 16 then
    scan z lo hi (active p q) [] (active p q).length
  else true

def Checked : Prop := ∀ z : Mode, ∀ p q lo hi : Bool, trial z p q lo hi = true

private theorem scan_covers {z : Mode} {lo hi : Bool} {pool p q : List Node} {n : Nat}
    (hs : scan z lo hi pool p n = true) (hw : q ⊆ pool) (hn : (p++q).Nodup)
    (hl : q.length = n) : splits z lo hi (p++q) = true := by
  induction n generalizing p q with
  | zero =>
    have hq : q = [] := by cases q <;> simp_all
    rw [hq,List.append_nil]
    exact hs
  | succ n ih =>
    rw [scan] at hs
    cases q with
    | nil => simp at hl
    | cons x q =>
      have hxs := List.all_eq_true.mp hs x (hw (by simp))
      have hx : x ∉ p := by
        intro h
        exact (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
      simp [hx] at hxs
      have hq : q ⊆ pool := fun i hi => hw (List.mem_cons_of_mem _ hi)
      simpa using ih hxs hq (by simpa using hn) (by simpa using hl)

theorem impossible {z : Mode} {p q lo hi : Bool} {l u : List Node}
    (ok : Checked) (hw : ∀ i, i ∈ l++u ↔ i ∈ active p q) (hn : (l++u).Nodup)
    (ha : dual z lo hi l u = true)
    (hp : 26 ≤ Ray.fee (low z) (pair p) lo + Ray.fee (2-low z) (pair q) hi)
    (hl : fee (low z) (pair p) lo + fee (2-low z) (pair q) hi < 16) : False := by
  have hs : scan z lo hi (active p q) [] (active p q).length = true := by
    simpa only [trial, hp, hl, and_self, ↓reduceIte] using ok z p q lo hi
  have hm : l++u ⊆ active p q := fun i => (hw i).mp
  have hr : active p q ⊆ l++u := fun i => (hw i).mpr
  have h₁ := hn.length_le_of_subset hm
  have h₂ := (show (active p q).Nodup by cases p <;> cases q <;> decide).length_le_of_subset hr
  have hv : splits z lo hi (l++u) = true :=
    scan_covers (p:=[]) hs hm (by simpa using hn) (Nat.le_antisymm h₁ h₂)
  have hb := List.all_eq_true.mp hv l.length (List.mem_range.mpr (by simp;omega))
  simp [ha] at hb

end LangtonsAnt.OddTransit.Tide
