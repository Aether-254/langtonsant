import Init

/-!
# A five-slot seam checker

One odd row has four visits, the other five. Its extra white (zeta)
belongs to the upper row when z is true and to the lower otherwise.
When it touches this seam, four matched white labels and zeta can
occur on the two paths. We ask whether both of the thin row's whites
are present (alignment), and whether the other row could send all
three of its whites into the same seam.
-/

namespace LangtonsAnt.OddTransit.Spark

inductive Node where
  | U | D | V | C | a | b | c | d | zeta
  deriving DecidableEq, Repr

open Node

/-- Lower upward transit U, upper downward transit D, upper upward V,
    lower downward C. White predecessors a,b,c,d pair to U,C,D,V. -/
def mate : Node → Node
  | a => U | b => C | c => D | d => V | n => n

def high (z : Bool) : Node → Bool
  | D | V | c | d => true | zeta => z | _ => false

def whites : List Node := [a,b,c,d,zeta]

def start (s : Bool) := if s then D else U
def finish (s : Bool) := if s then C else V

def path (s : Bool) (l : List Node) : List Node := start s :: (l ++ [finish s])

def arcs : List Node → List (Node × Node)
  | i::j::l => (i,j) :: arcs (j::l)
  | _ => []

def edges (l r : List Node) := arcs (path false l) ++ arcs (path true r)

def lit (z : Bool) (e : Node × Node) := high z e.1 != high z e.2

def dx (z : Bool) (i : Node) : Int := if high z i then 1 else -1

structure Delta where
  strand : Int
  x : Int
  t : Int
  deriving Repr

def Delta.add (d e : Delta) := Delta.mk (d.strand + e.strand) (d.x + e.x) (d.t + e.t)
def Delta.sub (d e : Delta) := Delta.mk (d.strand - e.strand) (d.x - e.x) (d.t - e.t)

/-- A pair of events in the same lane with strictly increasing score
    cannot differ horizontally by one. If both lie on the same strand,
    their score can increase only by time or by moving west. -/
def Delta.allow (d : Delta) : Bool :=
  d.strand != 0 || (d.x != 1 && d.x != -1 && (decide (2*d.x < d.t) || decide (d.x < 0)))

def locate (z s : Bool) (goal : Node) (x t : Int) : List Node → Delta
  | i::j::l =>
    if goal = i then ⟨if s then 1 else 0,x,t⟩
    else locate z s goal (x+dx z j) (t+1) (j::l)
  | _ => ⟨if s then 1 else 0,x,t⟩

def point (z : Bool) (l r : List Node) (i : Node) : Delta :=
  if i ∈ path false l then locate z false i 0 0 (path false l)
  else locate z true i 0 0 (path true r)

def debt (z : Bool) (l r : List Node) (i j : Node) := (point z l r j).sub (point z l r i)

def fees (z : Bool) (l r : List Node) := ((l++r).filter (· != zeta)).map fun i => debt z l r i (mate i)

def feasible (ds : List Delta) : Bool :=
  ds.all fun u => u.allow && ds.all fun v => (u.add v).allow

/-- A vanishing two-strand displacement, possibly after adding or
    subtracting one already established same-lane constraint. -/
def origin (d : Delta) := d.strand == 0 && d.x == 0

def forced (ds : List Delta) (d : Delta) := origin d ||
  ds.any fun v => origin (d.add v) || origin (d.sub v)

def adjust (d : Delta) (x : Int) := Delta.mk d.strand (d.x+x) d.t

def alignedDelta (z : Bool) (l r : List Node) :=
  adjust (if z then debt z l r U C else debt z l r V D) 1

def compatible (off : Delta) (al : Bool) (ds : List Delta) :=
  feasible ds && (if al then !(forced ds (adjust off (-1)) || forced ds (adjust off 1))
    else !forced ds off)

/-- Two distinct white visits in one lane force an intervening black. -/
def middleOK (z : Bool) (l r : List Node) (ds : List Delta)
    (es : List (Node × Node)) (i j : Node) :=
  i == j || !forced ds (debt z l r i j) ||
  es.any fun q => !(lit z q) &&
    (feasible (debt z l r i q.1 :: debt z l r q.1 j :: ds) ||
     feasible (debt z l r j q.1 :: debt z l r q.1 i :: ds))

def admit (z al : Bool) (l r : List Node) : Bool :=
  let es := edges l r
  let ds := fees z l r
  let off := alignedDelta z l r
  compatible off al ds &&
    (es.all fun e => lit z e ||
      es.any fun w => lit z w && compatible off al (debt z l r w.1 e.1 :: ds)) &&
    (es.all fun x => !lit z x ||
      es.all fun y => !lit z y || middleOK z l r ds es x.1 y.1)

def result (z al : Bool) (q : List Node) : Bool :=
  if z then (decide (a ∈ q) == al) && (decide (b ∈ q) == al) && !(decide (c∈q) && decide (d∈q))
  else (decide (c ∈ q) == al) && (decide (d ∈ q) == al) && !(decide (a∈q) && decide (b∈q))

def check (z al : Bool) (l : List Node) (i : Nat) :=
  result z al l || !admit z al (l.take i) (l.drop i)

def splits (z : Bool) (l : List Node) : Bool :=
  decide (zeta ∉ l) || (List.range (l.length+1)).all fun i => check z false l i && check z true l i

def scan (z : Bool) (l : List Node) : Nat → Bool
  | 0 => splits z l
  | n+1 => splits z l && whites.all fun i => decide (i ∈ l) || scan z (l ++ [i]) n

private theorem scan_covers {z : Bool} {p q : List Node} {n : Nat}
    (hs : scan z p n = true) (hw : q ⊆ whites) (hn : (p++q).Nodup)
    (hl : q.length ≤ n) : splits z (p++q) = true := by
  induction n generalizing p q with
  | zero =>
    have hq : q = [] := by cases q <;> simp_all
    rw [hq, List.append_nil]
    exact hs
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at hs
    cases q with
    | nil => simpa using hs.1
    | cons x q =>
      have hxs := List.all_eq_true.mp hs.2 x (hw (by simp))
      have hx : x ∉ p := by
        intro h
        exact (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
      simp [hx] at hxs
      have hq : q ⊆ whites := fun i hi => hw (List.mem_cons_of_mem _ hi)
      simpa using ih hxs hq (by simpa using hn) (by simp at hl;omega)

theorem result_of_scan {z al : Bool} {l r : List Node} (hs : scan z [] 5 = true)
    (hw : l++r ⊆ whites) (hn : (l++r).Nodup) (he : zeta ∈ l++r)
    (ha : admit z al l r = true) : result z al (l++r) = true := by
  have hl : (l++r).length ≤ 5 := hn.length_le_of_subset hw
  have hv : splits z (l++r) = true :=
    scan_covers (p:=[]) hs hw (by simpa using hn) hl
  simp only [splits,he,not_true_eq_false,decide_false,Bool.false_or] at hv
  have hb := List.all_eq_true.mp hv l.length (List.mem_range.mpr (by simp;omega))
  have hc : check z al (l++r) l.length = true := by
    cases al
    · exact (Bool.and_eq_true_iff.mp hb).1
    · exact (Bool.and_eq_true_iff.mp hb).2
  simpa [check,ha] using hc

end LangtonsAnt.OddTransit.Spark
