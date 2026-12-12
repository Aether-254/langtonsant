import TenBuckets

/-!
A row contains one **eastern suffix** z. All possible masks for the column
immediately west of z are represented by bit vectors. Lanes.w records the
column when the ant is further west, while Lanes.e2 ... Lanes.e10 record
the column when the ant has just launched into z at the indicated level.
Only a nonempty E lane needs a replay of z; no enumeration of the 2048
possible first columns is required. A target row need not be unique.
-/
namespace LangtonsAnt.WidthTen

structure Row where
  z : Nat
  l : Lanes
  deriving Inhabited, Repr

/-- Inclusion checks on the five incoming heights from the west. -/
def leftCheck (r : Row) : Bool :=
  r.l.w == 0 || launches.all (fun y => transfer r.l.w r.l y .east)

/-- Check a launch into the suffix, given a proposed target row on return. -/
def rightCheck (f : Nat) (r t : Row) (y : Int) : Bool :=
  if r.l.east y = 0 then true
  else match go f r.z 0 y .east with
  | .wall | .seed => true
  | .timeout => false
  | .west z' h => z' == t.z && transfer (r.l.east y) t.l h .west

/-- Abstract closure, allowing each checked edge its own stopping budget. -/
structure Roster (D : Row → Prop) : Prop where
  start : ∃ r, D r ∧ r.z = 0 ∧ r.l.w.testBit 0 = true
  left : ∀ r, D r → leftCheck r = true
  right : ∀ r, D r → ∀ y ∈ launches, ∃ f t, D t ∧ rightCheck f r t y = true

/-- The optional proof hint `target i y` is a bounded row index. It need
not be correct on unused branches. The checker verifies actual mask equality
whenever a nonempty lane returns. -/
def rowCheck (n f : Nat) (rows : Nat → Row) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  leftCheck (rows i) && launches.all (fun y =>
    decide (target i y < n) && rightCheck f (rows i) (rows (target i y)) y)

def rosterCheck (n f : Nat) (rows : Nat → Row) (target : Nat → Int → Nat) : Bool :=
  decide (0 < n) && ((rows 0).z == 0) && (rows 0).l.w.testBit 0 &&
    (List.range n).all (rowCheck n f rows target)

def RowAt (rows : Nat → Row) (n : Nat) (r : Row) : Prop := ∃ i, i < n ∧ rows i = r

theorem roster_of_check {n f : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (h : rosterCheck n f rows target = true) : Roster (RowAt rows n) := by
  simp only [rosterCheck,rowCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.mem_range] at h
  refine ⟨⟨rows 0,⟨0,h.1.1.1,rfl⟩,h.1.1.2,h.1.2⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (h.2 i hi).1
  · rintro _ ⟨i,hi,rfl⟩ y hy
    obtain ⟨hj,he⟩ := (h.2 i hi).2 y hy
    exact ⟨f,rows (target i y),⟨_,hj,rfl⟩,he⟩

def Waiting (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  r.l.w.testBit a = true ∧
    (s.pos.1 < X ∨ (s.pos.1 = X ∧ s.dir = .east ∧ weight s.pos-B ∈ launches))

def Away (X B : Int) (r : Row) (a : Nat) (s : State) : Prop :=
  s.pos.1 = X+1 ∧ s.dir = .east ∧ (r.l.east (weight s.pos-B)).testBit a = true

def AtRow (D : Row → Prop) (X B : Int) (s : State) : Prop :=
  ∃ r a, D r ∧ a < 2048 ∧ ColMask X B s.board a ∧ CellMask (X+1) B s.board r.z ∧
    (Waiting X B r a s ∨ Away X B r a s)

theorem AtRow.bound {D : Row → Prop} {X B : Int} {s : State} (h : AtRow D X B s) :
    s.pos.1 ≤ X+1 := by
  obtain ⟨_,_,_,_,_,_,⟨_,h|⟨h,_,_⟩⟩|⟨h,_,_⟩⟩ := h <;> omega

theorem transfer_at_row {D : Row → Prop} {X B : Int} {a A : Nat} {s : State} {r : Row}
    (hr : D r) (hA : A.testBit a = true) (ha : a < 2048)
    (hc : ColMask X B s.board a) (hz : CellMask (X+1) B s.board r.z)
    (hx : s.pos.1 = X) (hd : s.dir.horizontal = true)
    (hs : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10)
    (ht : transfer A r.l (weight s.pos-B) s.dir = true) :
    AtRow D X B (step (step s)) := by
  obtain ⟨hv,hc',hx',hy',hd',hh,hz',hg⟩ :=
    pair_step hc hz hx hd (hs 0) (hs 1) (hs 2)
  have hs' : B ≤ weight s.pos ∧ weight s.pos ≤ B+10 := hs 0
  obtain ⟨ha',hA'⟩ := transfer_sound ht hA ha (by omega) hv hg
  refine ⟨_,_,hr,ha',hc',hz',?_⟩
  rw [← hd'] at hx' hh hA'
  rw [← hy'] at hA'
  cases he : (step (step s)).dir <;> rw [he] at hh hx' hA'
  · contradiction
  · exact Or.inr ⟨hx', he, hA'⟩
  · contradiction
  · change (step (step s)).pos.1 = X + (-1) at hx'
    exact Or.inl ⟨hA',Or.inl (by omega)⟩

#print axioms roster_of_check
#print axioms transfer_at_row

end LangtonsAnt.WidthTen
