import SparkGraph

/-!
# Six active white phases on a two-strand seam

Two extra phases, zeta and eta, supplement the four matched labels.
The pair z records which of the extra phases belong to the upper row.
Only the case where neither row is aligned is needed. The admission
test uses the lower row's nonalignment and otherwise reuses the
linear inequalities from the five-label proof.
-/

namespace LangtonsAnt.OddTransit.Comet
open Spark (Delta origin feasible forced adjust compatible)

abbrev Mode := Bool × Bool

inductive Node where
  | U | D | V | C | a | b | c | d | zeta | eta
  deriving DecidableEq, Repr

open Node

/-- Lower upward transit U, upper downward transit D, upper upward V,
    lower downward C. White predecessors a,b,c,d pair to U,C,D,V. -/
def mate : Node → Node
  | a => U | b => C | c => D | d => V | n => n

def high (z : Mode) : Node → Bool
  | D | V | c | d => true | zeta => z.1 | eta => z.2 | _ => false

def whites : List Node := [a,b,c,d,zeta,eta]

def start (s : Bool) := if s then D else U
def finish (s : Bool) := if s then C else V

def path (s : Bool) (l : List Node) : List Node := start s :: (l ++ [finish s])

def arcs : List Node → List (Node × Node)
  | i::j::l => (i,j) :: arcs (j::l)
  | _ => []

def edges (l r : List Node) := arcs (path false l) ++ arcs (path true r)

def lit (z : Mode) (e : Node × Node) := high z e.1 != high z e.2

def dx (z : Mode) (i : Node) : Int := if high z i then 1 else -1

def locate (z : Mode) (s : Bool) (goal : Node) (x t : Int) : List Node → Delta
  | i::j::l =>
    if goal = i then ⟨if s then 1 else 0,x,t⟩
    else locate z s goal (x+dx z j) (t+1) (j::l)
  | _ => ⟨if s then 1 else 0,x,t⟩

def point (z : Mode) (l r : List Node) (i : Node) : Delta :=
  if i ∈ path false l then locate z false i 0 0 (path false l)
  else locate z true i 0 0 (path true r)

def debt (z : Mode) (l r : List Node) (i j : Node) := (point z l r j).sub (point z l r i)

def fees (z : Mode) (l r : List Node) := ((l++r).filter (fun x => x != zeta && x != eta)).map fun i => debt z l r i (mate i)

def alignedDelta (z : Mode) (l r : List Node) :=
  adjust (debt z l r U C) 1

/-- Two distinct white visits in one lane force an intervening black. -/
def middleOK (z : Mode) (l r : List Node) (ds : List Delta)
    (es : List (Node × Node)) (i j : Node) :=
  i == j || !forced ds (debt z l r i j) ||
  es.any fun q => !(lit z q) &&
    (feasible (debt z l r i q.1 :: debt z l r q.1 j :: ds) ||
     feasible (debt z l r j q.1 :: debt z l r q.1 i :: ds))

def admit (z : Mode) (al : Bool) (l r : List Node) : Bool :=
  let es := edges l r
  let ds := fees z l r
  let off := alignedDelta z l r
  compatible off al ds &&
    (es.all fun e => lit z e ||
      es.any fun w => lit z w && compatible off al (debt z l r w.1 e.1 :: ds)) &&
    (es.all fun x => !lit z x ||
      es.all fun y => !lit z y || middleOK z l r ds es x.1 y.1)

def splits (z : Mode) (l : List Node) : Bool :=
  (List.range 7).all fun i => !admit z false (l.take i) (l.drop i)

def scan (z : Mode) (l : List Node) : Nat → Bool
  | 0 => splits z l
  | n+1 => whites.all fun i => decide (i ∈ l) || scan z (l ++ [i]) n

private theorem scan_covers {z : Mode} {p q : List Node} {n : Nat}
    (hs : scan z p n = true) (hw : q ⊆ whites) (hn : (p++q).Nodup)
    (hl : q.length = n) : splits z (p++q) = true := by
  induction n generalizing p q with
  | zero =>
    have hq : q = [] := by cases q <;> simp_all
    rw [hq, List.append_nil]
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
      have hq : q ⊆ whites := fun i hi => hw (List.mem_cons_of_mem _ hi)
      simpa using ih hxs hq (by simpa using hn) (by simpa using hl)

theorem impossible {z : Mode} {l r : List Node} (hs : scan z [] 6 = true)
    (hw : l++r ⊆ whites) (hn : (l++r).Nodup) (he : whites ⊆ l++r)
    (ha : admit z false l r = true) : False := by
  have h₁ : (l++r).length ≤ 6 := hn.length_le_of_subset hw
  have h₂ : 6 ≤ (l++r).length :=
    (show whites.Nodup by decide).length_le_of_subset he
  have hl : (l++r).length = 6 := by omega
  have hv : splits z (l++r) = true :=
    scan_covers (p:=[]) hs hw (by simpa using hn) hl
  have hb := List.all_eq_true.mp hv l.length (List.mem_range.mpr (by simp at h₁;omega))
  simp [ha] at hb

end LangtonsAnt.OddTransit.Comet
