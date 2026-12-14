import FourteenContact

namespace LangtonsAnt.Fourteen.Corner
set_option maxHeartbeats 0

def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => pack n f ||| (if f n then 2^n else 0)

theorem pack_bit (n i : Nat) (f : Nat → Bool) :
    (pack n f).testBit i = if i<n then f i else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    by_cases e : i=n
    · subst i;cases f n <;> simp
    · by_cases hi : i<n
      · have hn : i<n+1 := by omega
        cases f n <;> simp [hi,hn,Ne.symm e]
      · have hn : ¬i<n+1 := by omega
        cases f n <;> simp [hi,hn,Ne.symm e]

/-- Drop d visible pairs, retaining previously known bits when the translated
    observer partly overlaps its old location. -/
def project (high : Bool) (d b m : Nat) : Nat :=
  if d=0 then m else
  pack 12 fun i =>
    let p := cell high i
    let x := p.1 + d
    let y := p.2 - d
    if x<y then m.testBit (index high x y)
    else b.testBit (15*((x-y).toNat/2)+(x+y).toNat)

variable {X B : Int} {a : Board} {b m t h : Nat} {high : Bool} {s : State}

theorem Hidden.projected (ha : Hidden high X B a m)
    (hv : Visible X B a b) (d : Nat) :
    Hidden high (X+d) B a (project high d b m) := by
  by_cases hd : d=0
  · simp [hd,project,ha]
  intro x y hxy
  have e : atXY (X+d) B x y = atXY X B (x+d) (y-d) := by
    apply Prod.ext <;> simp only [atXY] <;> omega
  rw [e]
  simp only [project,ite_eq_right hd,pack_bit,ite_eq_left (range hxy),cell_index hxy]
  split
  · apply ha
    cases high <;> simp only [Inside,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · exact vis_read hv (by omega) (by unfold Inside at hxy;omega) (by unfold Inside at hxy;omega)

theorem Hidden.west (ha : Hidden high X B s.board m) (hw : WestAt X B s t b h) :
    Hidden high X B (run s t).board m := by
  intro x y hxy
  rw [hw.2.2.2.2.2 _ (by simp only [lambda,atXY];unfold Inside at hxy;omega),ha x y hxy]

theorem hidden_zero (fresh : ∀ p : Point, X-3 ≤ p.1 → a p=false) (high : Bool) :
    Hidden high X B a 0 := by
  intro x y hxy
  have hpos : X-3 ≤ (atXY X B x y).1 := by
    cases high <;> simp only [Inside,Bool.false_eq_true,↓reduceIte,atXY] at * <;> omega
  rw [fresh _ hpos]
  simp

theorem visible_zero (fresh : ∀ p : Point, X-3 ≤ p.1 → a p=false) :
    Visible X B a 0 := by
  intro p h _
  rw [fresh _ (by simp only [point];omega)]
  simp

end LangtonsAnt.Fourteen.Corner
