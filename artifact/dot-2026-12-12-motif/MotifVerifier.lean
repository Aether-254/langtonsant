import MotifPotential

/-!
# A verifier for compressed history partitions

A binary trie maps recent signs to a potential index. We visit both
values of every unresolved bit, stopping as soon as both source and
target indices are determined. Each leaf either passes the eight
potential checks or exhibits an impossible physical return.
-/

namespace LangtonsAnt.S120.Motif

inductive Trie
  | leaf (id : Nat)
  | fork (lo hi : Trie)

namespace Trie

def step : Trie → Bool → Trie
  | .leaf a, _ => .leaf a
  | .fork a b, x => if x then b else a

def done : Trie → Bool
  | .leaf _ => true
  | .fork _ _ => false

def id : Trie → Nat
  | .leaf a => a
  | .fork _ _ => 0

def height : Trie → Nat
  | .leaf _ => 0
  | .fork a b => max (height a) (height b) + 1

def read (x : Trie) : List Bool → Nat
  | [] => x.id
  | b :: bs => read (step x b) bs

theorem read_done {x : Trie} (h : x.done = true) (bs : List Bool) : x.read bs = x.id := by
  cases x with
  | fork _ _ => contradiction
  | leaf a =>
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih

theorem read_take (x : Trie) (bs : List Bool) {n : Nat} (hn : x.height ≤ n) :
    x.read (bs.take n) = x.read bs := by
  induction bs generalizing x n with
  | nil => simp
  | cons b bs ih =>
    cases x with
    | leaf a => rw [read_done (by rfl), read_done (by rfl)]
    | fork a c =>
      rw [height] at hn
      cases n with
      | zero => omega
      | succ n =>
        rw [List.take_succ_cons, read, read]
        apply ih
        cases b <;> simp only [step, ite_true, Bool.false_eq_true, ite_false] <;> omega

end Trie

def violation (xs : List Bool) :=
  [6,10,14].any (fun n => banned (xs.take n))

theorem no_violation {xs ys : List Bool} (hc : clean (xs ++ ys)) :
    violation xs = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp hv
  have ha := hc (xs.take n) (xs.drop n ++ ys) (by rw [← List.append_assoc, List.take_append_drop])
  exact Bool.false_ne_true (ha.symm.trans hn)

def accept (u v : Bool) (s t : Trie) (pre : List Bool) : Bool :=
  s.done && t.done && (base s.id t.id u v || violation pre)

def check (u v : Bool) : Nat → Trie → Trie → List Bool → Bool
  | 0, s, t, pre => accept u v s t pre
  | n+1, s, t, pre =>
    if s.done && t.done then accept u v s t pre
    else check u v n (s.step false) (t.step false) (pre ++ [false]) &&
         check u v n (s.step true) (t.step true) (pre ++ [true])

theorem accept_sound {u v : Bool} {s t : Trie} {pre tail : List Bool}
    (ha : accept u v s t pre = true) (hc : clean (pre ++ tail)) :
    base (s.read tail) (t.read tail) u v = true := by
  simp only [accept, no_violation hc, Bool.or_false, Bool.and_eq_true] at ha
  rw [Trie.read_done ha.1.1, Trie.read_done ha.1.2]
  exact ha.2

theorem check_sound {n : Nat} {u v : Bool} {s t : Trie} {pre tail : List Bool}
    (ha : check u v n s t pre = true) (hc : clean (pre ++ tail)) (hlen : n ≤ tail.length) :
    base (s.read tail) (t.read tail) u v = true := by
  induction n generalizing s t pre tail with
  | zero => exact accept_sound ha hc
  | succ n ih =>
    rw [check] at ha
    split at ha
    · exact accept_sound ha hc
    · cases tail with
      | nil => simp at hlen
      | cons x xs =>
        rw [List.length_cons] at hlen
        have hc' : clean ((pre ++ [x]) ++ xs) := by simpa only [List.append_assoc,
          List.singleton_append] using hc
        rw [Trie.read, Trie.read]
        cases x
        · exact ih (Bool.and_eq_true_iff.mp ha).1 hc' (by omega)
        · exact ih (Bool.and_eq_true_iff.mp ha).2 hc' (by omega)

/-- Check a 13-sign history and the next outgoing sign, fixing its two
central transition bits before consulting the compressed trie. -/
def verify (s : Trie) (u v : Bool) : Bool :=
  check u v 12 (s.step u) ((s.step v).step u) [v,u]

theorem verify_sound {s : Trie} {u v : Bool} {tail : List Bool}
    (ha : verify s u v = true) (hc : clean (v :: u :: tail)) (hlen : 12 ≤ tail.length) :
    base (s.read (u :: tail)) (s.read (v :: u :: tail)) u v = true :=
  check_sound (n := 12) (s := s.step u) (t := (s.step v).step u) (pre := [v,u])
    (tail := tail) ha hc hlen

end LangtonsAnt.S120.Motif
