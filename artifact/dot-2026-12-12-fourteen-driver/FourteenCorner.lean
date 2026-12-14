import FourteenVisibleSeed

/-!
# Two triangular western observers for diagonal span fourteen

Use local coordinates x = p.1 - X and y = p.2 - B + X. The cut
is x = y. The low observer retains the western cells y ≤ 3, the high
observer those with 4 ≤ x. Each sees twelve cells. All theorems here
are geometric; they say nothing about reachability of abstract masks.
-/
namespace LangtonsAnt.Fourteen.Corner
set_option maxHeartbeats 0

def atXY (X B x y : Int) : Point := (X+x,B-X+y)
def xx (X : Int) (p : Point) : Int := p.1-X
def yy (X B : Int) (p : Point) : Int := p.2-B+X

theorem coords (X B : Int) (p : Point) :
    atXY X B (xx X p) (yy X B p) = p := by
  apply Prod.ext <;> simp only [atXY,xx,yy] <;> omega

theorem atXY_injective {X B x y x' y' : Int} (h : atXY X B x y = atXY X B x' y') :
    x=x' ∧ y=y' := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [atXY] at hx hy;omega

theorem xy_weight (X B : Int) (p : Point) :
    xx X p + yy X B p = weight p-B := by
  simp only [xx,yy,weight];omega

theorem xy_move (X B : Int) (p : Point) (d : Direction) :
    (xx X (move p d), yy X B (move p d)) =
    move (xx X p, yy X B p) d := by
  cases d <;> apply Prod.ext <;> simp only [move,xx,yy] <;> omega

abbrev Inside (high : Bool) (x y : Int) : Prop :=
  x<y ∧ 0≤x+y ∧ x+y≤14 ∧ (if high then 4≤x else y≤3)

def row (high : Bool) (x y : Int) : Nat := (if high then 7-x else y).toNat
def col (high : Bool) (x y : Int) : Nat := (if high then 14-x-y else x+y).toNat
def index (high : Bool) (x y : Int) : Nat :=
  let j := row high x y
  j*(j-1)+col high x y

variable {a : Board} {high : Bool} {X B x y u v : Int} {m b : Nat}

theorem bounds (h : Inside high x y) :
    1≤row high x y ∧ row high x y≤3 ∧ col high x y<2*row high x y := by
  cases high <;> simp only [Inside,row,col,↓reduceIte,Bool.false_eq_true] at * <;> omega

theorem range (h : Inside high x y) : index high x y < 12 := by
  obtain ⟨h1,h3,hc⟩ := bounds h
  simp only [index]
  have hs : row high x y=1 ∨ row high x y=2 ∨ row high x y=3 := by omega
  rcases hs with e|e|e <;> rw [e] <;> omega

def rowOf (i : Nat) : Nat := if i<2 then 1 else if i<6 then 2 else 3
def cell (high : Bool) (i : Nat) : Point :=
  let j := rowOf i
  let c : Int := (i-j*(j-1):Nat)
  if high then (7-j,7+j-c) else (c-j,j)

theorem cell_index (h : Inside high x y) : cell high (index high x y)=(x,y) := by
  obtain ⟨h1,h3,hc⟩ := bounds h
  have hs : row high x y=1 ∨ row high x y=2 ∨ row high x y=3 := by omega
  have hr : rowOf (index high x y) = row high x y := by
    simp only [rowOf,index]
    rcases hs with e|e|e <;> simp only [e] <;> split <;> first | omega | (split <;> omega)
  have eq : index high x y-row high x y*(row high x y-1)=col high x y := by
    simp [index]
  simp only [cell,hr,eq]
  cases high <;> simp only [Inside,row,col,↓reduceIte,Bool.false_eq_true] at * <;>
    apply Prod.ext <;> simp only <;> omega

def Hidden (high : Bool) (X B : Int) (a : Board) (m : Nat) : Prop :=
  ∀ x y : Int, Inside high x y →
    a (atXY X B x y) = m.testBit (index high x y)

theorem Hidden.flip_at (ha : Hidden high X B a m) (h : Inside high x y) :
    Hidden high X B (flip a (atXY X B x y)) (m ^^^ 2^(index high x y)) := by
  intro u v hu
  rw [Nat.testBit_xor,Nat.testBit_two_pow,← ha u v hu]
  by_cases e : index high x y = index high u v
  · have eq := cell_index h
    rw [e,cell_index hu] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [flip]
  · have ne : atXY X B u v ≠ atXY X B x y := by
      intro hp
      obtain ⟨rfl,rfl⟩ := atXY_injective hp
      exact e rfl
    simp [flip_other _ ne,e]

theorem Hidden.flip_outside (ha : Hidden high X B a m) (h : ¬ Inside high x y) :
    Hidden high X B (flip a (atXY X B x y)) m := by
  intro u v hu
  have hn : atXY X B u v ≠ atXY X B x y := by
    intro hp
    obtain ⟨rfl,rfl⟩ := atXY_injective hp
    exact h hu
  rw [flip_other _ hn,ha _ _ hu]

theorem vis_read (ha : Visible X B a b) (hxy : y≤x) (h0 : 0≤x+y) (h14 : x+y≤14) :
    a (atXY X B x y) = b.testBit (15*((x-y).toNat/2)+(x+y).toNat) := by
  have he : atXY X B x y = point X B ((x-y).toNat/2) (x+y).toNat := by
    apply Prod.ext <;> simp only [atXY,point] <;> omega
  rw [he,ha _ _ (by omega)]

theorem vis_flip (ha : Visible X B a b) {p : Point} (h : xx X p < yy X B p) :
    Visible X B (flip a p) b := by
  apply ha.flip_outside
  intro i j _ he
  subst p
  simp only [xx,yy,point] at h
  omega

end LangtonsAnt.Fourteen.Corner
