import TriadCanonical
import TriadReserve

/-!
# Signature chart and budget arithmetic

A partner can have any even and odd costs below the advertised horizon,
but the two shortfalls are identical. Both the account difference and
the lane imbalances are therefore useful lookup keys. Collisions never
invalidate a proof: a larger answer set only weakens the pruning.
-/
namespace LangtonsAnt.RankPorts.Triad

def lower : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 8
  | 5 => 19
  | 6 => 28
  | 7 => 36
  | _ => 0

def cutoff (n : Nat) : Nat :=
  if n ≤ 4 then 18 else if n = 5 then 26 else if n = 6 then 33 else 0

def target (n : Nat) := max (cutoff n) (lower n - 1)

theorem target_bound (n : Nat) (hn : n ≤ 7) : target n ≤ 28+n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

abbrev Chart := Nat → List (Nat × Shape)

def code (n e o i u j v : Nat) :=
  ((n*129 + (64+e-o))*129 + (64+i-u))*129 + (64+j-v)

def key (n e o : Nat) (x : Shape) := code n e o x.i x.u x.j x.v

def reverseKey (n e o : Nat) (x : Shape) := code n e o x.u x.i x.v x.j

def marked (a : Chart) (n e o : Nat) (x : Shape) : Bool :=
  (a (key n e o x)).any fun z => z.1 ≤ e+o && decide (z.2 = x)

def allMarked (a : Chart) (n e o : Nat) (x : Shape) : Bool :=
  cutoff n < e+o ||
    (marked a n e o x && marked a n e o (rotate .blue x) && marked a n e o (rotate .gold x))

theorem allMarked.ok {a : Chart} {n e o : Nat} {x : Shape} (h : allMarked a n e o x = true)
    (hm : e+o ≤ cutoff n) (r : Rail) : marked a n e o (rotate r x) = true := by
  simp only [allMarked,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
  have hx := h.resolve_left (by omega)
  cases r
  · exact hx.1.1
  · exact hx.1.2
  · exact hx.2

theorem reverseKey_eq {n e o δ : Nat} {p : Bool} {x y : Shape}
    (h : compatible p x y = true) :
    reverseKey n (e+δ) (o+δ) x = key n e o y := by
  simp only [compatible,laneOK,Bool.and_eq_true,beq_iff_eq] at h
  unfold reverseKey key code
  rw [show 64+(e+δ)-(o+δ) = 64+e-o by omega,show 64+x.u-x.i = 64+y.i-y.u by omega,
    show 64+x.v-x.j = 64+y.j-y.v by omega]

def account (p : Bool) := if p then 35 else 32

def limit (n : Nat) := 67 - lower (14-n)

def partner (a : Chart) (d e o : Nat) (x : Shape) : Bool :=
  if d < 8 || 33 < e+o then true else
    (List.range 7).any fun n => 14 ≤ d+n && odd d == odd n && lower n ≤ e+o &&
      (cutoff n < e+o ||
        (a (reverseKey n e o x)).any (fun z => z.1 ≤ e+o && compatible (odd d) x z.2))

def Cover (a : Chart) : Prop :=
  ∀ (w : Word), 14 ≤ w.span → ∀ (n : Nat), 0 < n → n ≤ 7 →
    lower n ≤ w.mass true n ∧ (w.mass true n ≤ cutoff n →
      marked a n (w.cost true n false) (w.cost true n true) (shape (w.front true n)) = true)

namespace Word
variable (w : Word)

def gap := 33 - w.P/4

theorem gap_eq (p : Bool) : money w.P false p + w.gap = account p := by
  have ht := wordPos_bounds w.read w.P
  rw [show wordPos w.read w.P = (3,-3) from w.drift] at ht
  have hp := w.period
  have hc := w.cap
  cases p <;> simp [money,account,gap] at ht ⊢ <;> omega

theorem rem (p : Bool) {d n : Nat} (h : d+n = w.span) :
    w.cost false d p + w.cost true n (!p) + w.gap = account p := by
  rw [← w.gap_eq]
  exact congrArg (· + w.gap) (w.cost_split false h p)

theorem rem_sum {d n : Nat} (h : d+n = w.span) :
    w.mass false d + w.mass true n + 2*w.gap = 67 := by
  have he := w.rem false h
  have ho := w.rem true h
  simp [mass,account] at he ho ⊢
  omega

theorem limit_ok {a : Chart} (ha : Cover a) (hw : 14 ≤ w.span)
    {d : Nat} (hd : 7 ≤ d) (hf : d ≤ 13) : w.mass false d ≤ limit d := by
  have ht := (ha w hw (14-d) (by omega) (by omega)).1
  have hg := w.mass_gap true (show 14-d ≤ w.span-d by omega) (by omega)
  have hr := w.rem_sum (show d+(w.span-d) = w.span by omega)
  unfold limit
  omega

theorem partner_ok {a : Chart} (ha : Cover a) (hw : 14 ≤ w.span)
    {d : Nat} (hd : d ≤ 13) :
    partner a d (account true - w.cost false d true) (account false - w.cost false d false)
      (shape (w.front false d)) = true := by
  let n := w.span-d
  have hn : d + n = w.span := by unfold n; omega
  have he := w.rem true hn
  have ho := w.rem false hn
  simp only [Bool.not_true, Bool.not_false] at he ho
  rw [show account true - w.cost false d true = w.cost true n false + w.gap by omega,
    show account false - w.cost false d false = w.cost true n true + w.gap by omega,partner]
  split
  · rfl
  next h =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    have hl : n ≤ 6 := by
      by_cases hk : 7 ≤ n
      · have h1 := (ha w hw 7 (by decide) (by decide)).1
        change 36 ≤ w.mass true 7 at h1
        have h2 := w.mass_gap true hk (by omega)
        unfold mass at h1 h2
        omega
      · omega
    obtain ⟨hm,ht⟩ := ha w hw n (by omega) (by omega)
    have hp : odd d = odd n := by
      have := w.span_even
      by_cases he : d%2 = 1
      · simp [odd,he,show n%2 = 1 by omega]
      · simp [odd,he,show n%2 ≠ 1 by omega]
    apply List.any_eq_true.mpr
    refine ⟨n,List.mem_range.mpr (by omega),?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    unfold mass at hm
    refine ⟨⟨⟨by omega,hp⟩,by omega⟩,?_⟩
    by_cases hsmall : cutoff n < w.cost true n false + w.gap + (w.cost true n true + w.gap)
    · exact .inl hsmall
    right
    specialize ht (by unfold mass; omega)
    have hc : compatible (odd d) (shape (w.front false d)) (shape (w.front true n)) = true := by
      have hx := w.opposite_front false hn
      simp only [Bool.not_false] at hx
      rw [← hx]
      exact compatible_ok (w.strip_legal false d)
    rw [reverseKey_eq hc]
    obtain ⟨z,hz,hz'⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hz'
    exact List.any_eq_true.mpr ⟨z,hz,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (by omega : z.1 ≤ w.cost true n false + w.gap +
        (w.cost true n true + w.gap)), by rw [hz'.2]; exact hc⟩⟩

end Word
end LangtonsAnt.RankPorts.Triad
