import Init

/-!
# The combinatorial shape of two adjacent four-visit rows

There are two oriented crossings of the seam: one starts at U, the
other at D. Besides the four transit endpoints, at most four nodes can
occur. They are the individual white predecessors in the two rows.
The labels remember *which* black transit each white precedes in rank;
there is no assumption that this is also the chronological order in
the chosen period.
-/

namespace LangtonsAnt.OddTransit.Light

inductive Node where
  | U | D | V | C | a | b | c | d
  deriving DecidableEq, Repr

open Node

/-- Lower upward transit U, upper downward transit D, upper upward V,
    lower downward C. White predecessors a,b,c,d pair to U,C,D,V. -/
def mate : Node → Node
  | a => U | b => C | c => D | d => V | n => n

def high : Node → Bool
  | D | V | c | d => true | _ => false

def whites : List Node := [a,b,c,d]

def start (s : Bool) := if s then D else U
def finish (s : Bool) := if s then C else V

def path (s : Bool) (l : List Node) : List Node := start s :: (l ++ [finish s])

def arcs : List Node → List (Node × Node)
  | i::j::l => (i,j) :: arcs (j::l)
  | _ => []

def edges (l r : List Node) := arcs (path false l) ++ arcs (path true r)

def lit (e : Node × Node) := high e.1 != high e.2

def dx (i : Node) : Int := if high i then 1 else -1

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
  d.strand != 0 || (d.x != 1 && d.x != -1 && (decide (0 < d.t) || decide (d.x < 0)))

def locate (s : Bool) (goal : Node) (x t : Int) : List Node → Delta
  | i::j::l =>
    if goal = i then ⟨if s then 1 else 0,x,t⟩
    else locate s goal (x+dx j) (t+1) (j::l)
  | _ => ⟨if s then 1 else 0,x,t⟩

def point (l r : List Node) (i : Node) : Delta :=
  if i ∈ path false l then locate false i 0 0 (path false l)
  else locate true i 0 0 (path true r)

def debt (l r : List Node) (i j : Node) := (point l r j).sub (point l r i)

def fees (l r : List Node) := (l++r).map fun i => debt l r i (mate i)

def feasible (ds : List Delta) : Bool :=
  ds.all fun u => u.allow && ds.all fun v => (u.add v).allow

def admit (l r : List Node) : Bool :=
  let es := edges l r
  let ds := fees l r
  feasible ds &&
    (es.all fun e => lit e ||
      es.any fun w => lit w && feasible (debt l r w.1 e.1 :: ds)) &&
    (!(es.all lit) || (decide (l.length ≤ 1) && decide (r.length ≤ 1)))

/-- Every ordered sublist of the four white labels, split at every
    possible point between the two crossing paths. The empty pair is
    the sole intended survivor. -/
def splits (l : List Node) : Bool :=
  l.isEmpty || (List.range (l.length+1)).all fun i => !(admit (l.take i) (l.drop i))

def scan (l : List Node) : Nat → Bool
  | 0 => splits l
  | n+1 => splits l && whites.all fun i => decide (i ∈ l) || scan (l ++ [i]) n

private theorem scan_covers {p q : List Node} {n : Nat}
    (hs : scan p n = true) (hw : q ⊆ whites) (hn : (p++q).Nodup)
    (hl : q.length ≤ n) : splits (p++q) = true := by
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

theorem empty_of_scan {l r : List Node} (hs : scan [] 4 = true)
    (hw : l++r ⊆ whites) (hn : (l++r).Nodup) (ha : admit l r = true) : l++r = [] := by
  have hl : (l++r).length ≤ 4 := hn.length_le_of_subset hw
  have he : splits (l++r) = true :=
    scan_covers (p:=[]) hs hw (by simpa using hn) hl
  rw [splits, Bool.or_eq_true] at he
  rcases he with he | he
  · simpa using he
  · have hb := List.all_eq_true.mp he l.length (List.mem_range.mpr (by simp;omega))
    simp [ha] at hb

end LangtonsAnt.OddTransit.Light
