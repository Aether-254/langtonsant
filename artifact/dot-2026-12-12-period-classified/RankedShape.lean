import RankedProject
import RankedMass

/-!
# The cheap-side filter for the two-ended scan

A signature consists of just four port sizes, two costs and a depth.
A small table will cover all prefixes costing at most 21. When the
unexplored suffix is cheap it must match such a signature scanned from
the other end. At their common layer the through-visits are exactly
one of the two rank parities. These count tests ignore time order and
hence only weaken the filter.
-/

namespace LangtonsAnt.RankPorts

structure Shape where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  deriving BEq, DecidableEq, Repr

def shape (f : Ports α) : Shape :=
  ⟨(f true false).length, (f true true).length,
    (f false false).length, (f false true).length⟩

theorem Models.lengths {f : Frontier} {u : Ports Int} (h : Models f u) (a b : Bool) :
    (f a b).length = (u a b).length := by
  obtain ⟨_, ht⟩ := h
  simpa using congrArg List.length (ht a b).exacts

theorem Models.shape_eq {f : Frontier} {u : Ports Int} (h : Models f u) :
    shape f = shape u := by simp [shape, h.lengths]

def nextSize (f : Frontier) (x y : Nat) (p a b : Bool) :=
  let c := previousLane p a b
  (if c then y else x) - (f (!a) c).length

def nextShape (f : Frontier) (x y : Nat) (p : Bool) : Shape :=
  ⟨nextSize f x y p true false, nextSize f x y p true true,
   nextSize f x y p false false, nextSize f x y p false true⟩

theorem Placed.next_size {ts : List Int} {r : Proposal} {v : Row Int} {f : Frontier}
    (h : Placed ts r v) (hf : Models f (ports true v)) (s p a b : Bool) :
    nextSize f (r false).length (r true).length p a b =
      (transfer s p (ports false v) a b).length := by
  simp only [nextSize, transfer, List.length_map, hf.lengths, ports]
  have he := port_sum (v (previousLane p a b)) (!a)
  generalize previousLane p a b = k at he ⊢
  cases k <;>
    simp only [Bool.false_eq_true, ↓reduceIte, (h.lanesEq false).size,
      (h.lanesEq true).size] <;> omega

theorem Placed.next_shape {ts : List Int} {r : Proposal} {v : Row Int} {f : Frontier}
    (h : Placed ts r v) (hf : Models f (ports true v)) (s p : Bool) :
    nextShape f (r false).length (r true).length p =
      shape (transfer s p (ports false v)) := by
  simp only [nextShape, shape, h.next_size hf s]

def laneOK (p : Bool) (i o a b : Nat) : Bool :=
  let q := (i + a + (if p then 1 else 0))/2
  let n := q + i - o
  i+a == o+b && o ≤ q+i && n%2 == 0 && n ≤ 2*i && n ≤ 2*q && 2*q ≤ n + 2*a

def compatible (p : Bool) (x y : Shape) : Bool :=
  laneOK p x.i x.u y.i y.u && laneOK p x.j x.v y.j y.v

private theorem count_through {xs : List (Event Int)} {p : Bool} (ha : Alternating p xs) :
    ∃ i o : Nat,
      i ≤ (port true true xs).length ∧ o ≤ (port false true xs).length ∧
      i + o = (xs.length + (if p then 1 else 0))/2 ∧
      (port true true xs).length + o = (port true false xs).length + i := by
  induction xs generalizing p with
  | nil => exact ⟨0,0, by cases p <;> decide⟩
  | cons e xs ih =>
    rw [Alternating] at ha
    obtain ⟨i, o, hi, ho, hq, he⟩ := ih ha.2
    have step (n a : Bool) :
        (port n a (e :: xs)).length = (port n a xs).length +
          (if (if a then e.enters else e.exits) == n then 1 else 0) := by
      simp only [port, List.length_map, ← List.countP_eq_length_filter, List.countP_cons]
    refine ⟨i + (if e.enters && p then 1 else 0), o + (if !e.enters && p then 1 else 0), ?_⟩
    rw [step, step, step, List.length_cons, ha.1]
    cases e.enters <;> cases p <;> simp at hq ⊢ <;> omega

private theorem lane_ok {xs : List (Event Int)} {p : Bool} (ha : Alternating p xs) :
    laneOK p (port true true xs).length (port true false xs).length
      (port false true xs).length (port false false xs).length = true := by
  obtain ⟨i, o, hi, ho, hq, he⟩ := count_through ha
  have ht := port_sum xs true
  have hf := port_sum xs false
  simp only [laneOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem compatible_ok {v : Row Int} {p : Bool} (h : Legal p v) :
    compatible p (shape (ports true v)) (shape (ports false v)) = true :=
  Bool.and_eq_true_iff.mpr ⟨lane_ok (h false).1, lane_ok (h true).1⟩

abbrev Atlas := Bool → Nat → Nat → Nat → List Shape

def marked (a : Atlas) (s : Bool) (d e o : Nat) (x : Shape) :=
  (a s d e o).any fun y => decide (x = y)

def cover (a : Atlas) : Prop :=
  ∀ (w : Word104) (s : Bool) (d : Nat), d ≤ w.span →
    w.cost s d false + w.cost s d true ≤ 21 →
    d ≤ 6 ∧ marked a s d (w.cost s d false) (w.cost s d true) (shape (w.front s d)) = true

def partner (a : Atlas) (s : Bool) (d e o : Nat) (x : Shape) : Bool :=
  if 21 < e + o then true else
    (List.range 7).any fun n => 14 ≤ d+n && odd d == odd n &&
      (a (!s) n o e).any (compatible (odd d) x)

theorem cover.partner_ok {a : Atlas} (ha : cover a) (w : Word104)
    (hw : 14 ≤ w.span) (s : Bool) {d : Nat} (hd : d ≤ w.span) :
    partner a s d (budget s false - w.cost s d false) (budget s true - w.cost s d true)
      (shape (w.front s d)) = true := by
  let n := w.span - d
  have he : d + n = w.span := by unfold n; omega
  have h₁ := w.cost_split s he true
  have h₂ := w.cost_split s he false
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [show budget s false - w.cost s d false = w.cost (!s) n true by omega,
    show budget s true - w.cost s d true = w.cost (!s) n false by omega, partner]
  split
  · rfl
  next h =>
    obtain ⟨hn, hh⟩ := ha w (!s) n (by omega) (by omega)
    have ho : odd d = odd n := by
      have := w.span_even
      by_cases hp : d % 2 = 1
      · simp [odd, hp, show n%2 = 1 by omega]
      · simp [odd, hp, show n%2 ≠ 1 by omega]
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hh
    have hy' : shape (w.front (!s) n) = y := of_decide_eq_true hxy
    subst y
    apply List.any_eq_true.mpr
    refine ⟨n, List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by omega, ho⟩, List.any_eq_true.mpr ⟨_, hy, ?_⟩⟩
    rw [← w.opposite_front s he]
    exact compatible_ok (w.strip_legal s d)

end LangtonsAnt.RankPorts
