import ShoreTone

/-!
# Small boolean checks on the two possible nonempty seams

Only a single unmatched white on each row participates. The
singleton matched token on one side can be either of its two labels.
The other side supplies both matched tokens in the same lane.
-/
namespace LangtonsAnt.OddTransit.Shore
open Comet Comet.Node

def orient : Mode := (false,true)

def allow (major : Bool) (l u : List Node) : Bool :=
  squareOK orient (path false l) && squareOK orient (path true u) &&
  alternating major (path false l) && alternating major (path true u) &&
  (admit orient false l u || admit orient true l u)

def loose (l u : List Node) : Bool :=
  squareOK orient (path false l) && squareOK orient (path true u) &&
  decide (l.length≠1 ∨ u.length≠1)

def pool (major alt : Bool) : List Node :=
  if major then [if alt then a else b,c,d,zeta,eta]
  else [a,b,if alt then c else d,zeta,eta]

def splits (f : List Node → List Node → Bool) (xs : List Node) : Bool :=
  (List.range (xs.length+1)).all fun i => !(f (xs.take i) (xs.drop i))

def scan (f : List Node → List Node → Bool) (q xs : List Node) : Nat → Bool
  | 0 => splits f xs
  | n+1 => q.all fun i => decide (i ∈ xs) || scan f q (xs ++ [i]) n

def test (major alt : Bool) := scan (allow major) (pool major alt) [] 5

def Checked := ∀ major alt : Bool, test major alt=true

private theorem scan_covers {f : List Node → List Node → Bool} {pool p q : List Node} {n : Nat}
    (hs : scan f pool p n = true) (hw : q ⊆ pool) (hn : (p++q).Nodup)
    (hl : q.length = n) : splits f (p++q) = true := by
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

theorem impossible {f : List Node → List Node → Bool} {q l u : List Node}
    (hs : scan f q [] q.length = true) (hw : ∀ i, i∈l++u ↔ i∈q)
    (hq : q.Nodup) (hn : (l++u).Nodup) (ha : f l u=true) : False := by
  have hm : l++u ⊆ q := fun i hi => (hw i).mp hi
  have hr : q ⊆ l++u := fun i hi => (hw i).mpr hi
  have hv : splits f (l++u) = true :=
    scan_covers (p:=[]) hs hm (by simpa using hn)
      (Nat.le_antisymm (hn.length_le_of_subset hm) (hq.length_le_of_subset hr))
  have hb := List.all_eq_true.mp hv l.length (List.mem_range.mpr (by simp;omega))
  simp [ha] at hb

theorem loose_check : scan loose [zeta,eta] [] 2 = true := by decide +kernel

end LangtonsAnt.OddTransit.Shore
