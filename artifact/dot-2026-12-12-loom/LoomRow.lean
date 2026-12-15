import LangtonsAnt

/-!
# Two-port row relations in a four-column strip

A crossing has one bit: inner (false) or outer (true). In a
normalized row, the entrance cells A and B have columns 1 and 3;
the exit cells C and D have columns 2 and 0. A and C are inner.
An entrance on B must turn inward. The two visited cells flip.
The Boolean on entrance says "from above"; on exit it says
"to above". Physical interpretation is proved separately.
-/
namespace LangtonsAnt.Loom

structure Tile where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

structure Jump where
  next : Tile
  up : Bool
  port : Bool

def fire (r : Tile) (side i : Bool) : Option Jump :=
  if i && (r.b == side) then none else
  let j := (!i) && (r.a != side)
  let up := if j then !r.d else r.c != i
  some ⟨⟨if i then r.a else !r.a, if i then !r.b else r.b,
    if j then r.c else !r.c, if j then !r.d else r.d⟩, up, j⟩

abbrev Bits := List Bool

def low (s i : Bool) (xs : Bits) : Bits := if s then xs else i :: xs

def high (s i : Bool) (xs : Bits) : Bits := if s then i :: xs else xs

/-- Project a sequence of complete visits to one row onto its two
interfaces. Between visits the next entrance must be on the side
of the preceding exit. Stop only on the lower side. -/
inductive Lift : Tile → Bool → Bits → Bits → Prop where
  | stop (r : Tile) : Lift r false [] []
  | hit {r : Tile} {s i : Bool} {z : Jump} {xs ys : Bits}
      (h : fire r s i = some z) (tail : Lift z.next z.up xs ys) :
      Lift r s (low s i (low z.up z.port xs)) (high s i (high z.up z.port ys))

def Bad (fs : List Bits) (xs : Bits) := ∃ u ∈ fs, u <:+: xs

theorem Bad.mono {fs : List Bits} {xs ys : Bits} (h : Bad fs xs) (he : xs <:+: ys) :
    Bad fs ys := by
  obtain ⟨u,hu,hi⟩ := h
  exact ⟨u,hu,hi.trans he⟩

def starts (fs : List Bits) (v : Bits) := fs.any (fun u => u.isPrefixOf v)

def marked (fs : List Bits) : Bits → Bool
  | [] => false
  | a::v => starts fs (a::v) || marked fs v

theorem starts_sound {fs : List Bits} {v : Bits} (h : starts fs v = true) : Bad fs v := by
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
  exact ⟨u,hu,(List.isPrefixOf_iff_prefix.mp he).isInfix⟩

theorem marked_sound {fs : List Bits} {v : Bits} (h : marked fs v = true) : Bad fs v := by
  induction v with
  | nil => contradiction
  | cons a v ih =>
    rw [marked] at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact starts_sound h
    · obtain ⟨u,hu,he⟩ := ih h
      exact ⟨u,hu,List.infix_cons he⟩

def both (f : Bool → Bool) := f false && f true

theorem both_ok {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  cases b
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

def matchLow (s i : Bool) (x : Bits) (k : Bits → Bool) : Bool :=
  if s then k x else
  match x with
  | [] => true
  | j::xs => if i == j then k xs else true

theorem match_low (s i : Bool) (xs : Bits) (k : Bits → Bool) :
    matchLow s i (low s i xs) k = k xs := by cases s <;> simp [matchLow,low]

def test (fs : List Bits) : Nat → Tile → Bool → Bits → Bits → Bool
  | 0,_,_,_,_ => false
  | n+1,r,s,x,v =>
    if !s && x.isEmpty then marked fs v else
    both fun i => matchLow s i x fun xs =>
      match fire r s i with
      | none => true
      | some z => matchLow z.up z.port xs fun us =>
        test fs n z.next z.up us (v ++ high s i (high z.up z.port []))

theorem test_sound {fs : List Bits} {n : Nat} {r : Tile} {s : Bool} {xs ys v : Bits}
    (h : Lift r s xs ys) (ht : test fs n r s xs v = true) : Bad fs (v ++ ys) := by
  induction h generalizing n v with
  | stop r =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.append_nil]
      exact marked_sound ht
  | @hit r s i z xs ys hf _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have hn : (!s && (low s i (low z.up z.port xs)).isEmpty) = false := by
        cases s <;> rfl
      rw [test,hn] at ht
      simp only [Bool.false_eq_true,ite_false] at ht
      have hh := both_ok ht i
      simp only [match_low,hf] at hh
      have hw := ih hh
      cases s <;> cases hu : z.up <;> simp [high,hu] at hw ⊢ <;> exact hw

def check (fs : List Bits) (fuel : Nat) (u : Bits) :=
  both fun a => both fun b => both fun c => both fun d =>
    test fs fuel ⟨a,b,c,d⟩ false u []

theorem check_sound {fs : List Bits} {fuel : Nat} {r : Tile} {xs ys : Bits}
    (h : Lift r false xs ys) (hc : check fs fuel xs = true) : Bad fs ys :=
  test_sound h (v:=[]) (both_ok (both_ok (both_ok (both_ok hc r.a) r.b) r.c) r.d)

def cover (fs : List Bits) : Nat → Bits → Bool
  | 0,v => starts fs v
  | n+1,v => starts fs v || (cover fs n (false::v) && cover fs n (true::v))

theorem cover_sound {fs : List Bits} {v : Bits} (xs : Bits)
    (h : cover fs xs.length v = true) : Bad fs (xs.reverse ++ v) := by
  induction xs generalizing v with
  | nil => exact starts_sound h
  | cons a xs ih =>
    rw [List.length_cons,cover] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (starts_sound h).mono List.infix_append_right
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    cases a
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2

theorem cover_bound {fs : List Bits} {n : Nat} (hc : cover fs n [] = true)
    {v : Bits} (hv : ¬ Bad fs v) : v.length < n := by
  apply Nat.lt_of_not_ge
  intro hn
  have hl : (v.take n).reverse.length = n := by simp [Nat.min_eq_left hn]
  have hd := cover_sound (fs:=fs) (v:=[]) (v.take n).reverse (by rwa [hl])
  rw [List.reverse_reverse,List.append_nil] at hd
  exact hv (hd.mono (List.take_prefix _ _).isInfix)

end LangtonsAnt.Loom
