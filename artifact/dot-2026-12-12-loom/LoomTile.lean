import LoomRow

/-!
# Geometry of the four cells

The horizontal reflection is forced by the invariant entry-axis
parity of the walk. The vertical reflection selects which side is
regarded as the lower side. An odd number of reflections exchanges
the two colors, so the same `fire` rule works in all orientations.
-/
namespace LangtonsAnt.Loom

def Within (L x : Int) : Prop := L ≤ x ∧ x ≤ L+3

def Strip (L : Int) (s : State) (n : Nat) : Prop :=
  ∀ k, k ≤ n → Within L (run s k).pos.1

def Vertical (s : State) := s.dir.horizontal = false

def down (s : State) := decide (s.dir = .south)

def outer (L x : Int) := decide (x=L ∨ x=L+3)

def refl (L Y : Int) (s : State) := decide (axisParity s = (L+Y)%2)

def src (L Y : Int) (h i : Bool) : Point :=
  (if h then (if i then L else L+2) else (if i then L+3 else L+1),Y)

def dst (L Y : Int) (h j : Bool) : Point :=
  (if h then (if j then L+3 else L+1) else (if j then L else L+2),Y)

def dye (h v c : Bool) : Bool := (c != h) != v

def tile (L Y : Int) (h v : Bool) (B : Board) : Tile :=
  ⟨dye h v (B (src L Y h false)), dye h v (B (src L Y h true)),
   dye h v (B (dst L Y h false)), dye h v (B (dst L Y h true))⟩

theorem src_eq {s : State} {L Y : Int} (hv : Vertical s) (hx : Within L s.pos.1)
    (hy : s.pos.2 = Y) : s.pos = src L Y (refl L Y s) (outer L s.pos.1) := by
  unfold Vertical at hv
  unfold Within at hx
  apply Prod.ext
  · simp [src,refl,axisParity,weight,hv,outer]
    split <;> split <;> omega
  · exact hy

theorem dst_outer (L Y : Int) (h j : Bool) : outer L (dst L Y h j).1 = j := by
  cases h <;> cases j <;> simp [outer,dst] <;> omega

theorem distinct (L Y : Int) (h i j : Bool) : dst L Y h j ≠ src L Y h i := by
  cases h <;> cases i <;> cases j <;> simp [src,dst] <;> omega

theorem dye_flip (h v c : Bool) : dye h v (!c) = !dye h v c := by
  cases h <;> cases v <;> cases c <;> rfl

theorem tile_flip (L Y : Int) (h v i j : Bool) (B : Board) :
    let r := tile L Y h v B
    tile L Y h v (flip (flip B (src L Y h i)) (dst L Y h j)) =
      ⟨if i then r.a else !r.a, if i then !r.b else r.b,
       if j then r.c else !r.c, if j then !r.d else r.d⟩ := by
  have a : src L Y h false ≠ src L Y h true := by cases h <;> simp [src] <;> omega
  have b : dst L Y h false ≠ dst L Y h true := by cases h <;> simp [dst] <;> omega
  have c := fun (x y : Bool) => (distinct L Y h x y).symm
  cases i <;> cases j <;> simp [tile,flip,a,a.symm,b,b.symm,c,distinct,dye_flip]

theorem tile_same {Y : Int} {p q : Point} (hp : p.2 ≠ Y) (hq : q.2 ≠ Y)
    (L : Int) (h v : Bool) (B : Board) :
    tile L Y h v (flip (flip B p) q) = tile L Y h v B := by
  have hs : ∀ i, src L Y h i ≠ p := fun i e => hp (congrArg Prod.snd e.symm)
  have hd : ∀ i, dst L Y h i ≠ p := fun i e => hp (congrArg Prod.snd e.symm)
  have as' : ∀ i, src L Y h i ≠ q := fun i e => hq (congrArg Prod.snd e.symm)
  have ad : ∀ i, dst L Y h i ≠ q := fun i e => hq (congrArg Prod.snd e.symm)
  simp [tile,flip,hs,hd,as',ad]

def depart (h i j : Bool) : Direction := if ((i || j) != h) then .west else .east

def choose (i d c : Bool) := (!i) && (c != d)

theorem first (L Y : Int) (h v i c : Bool) (d : Direction) (hv : d.horizontal = false)
    (hw : Within L (move (src L Y h i) (turn c d)).1) :
    let x := dye h v c
    let s := decide (d=.south) != v
    let j := choose i s x
    (i && (x == s)) = false ∧ turn c d = depart h i j ∧
      move (src L Y h i) (turn c d) = dst L Y h j := by
  cases d <;> cases h <;> cases v <;> cases i <;> cases c <;>
    simp [Direction.horizontal,Direction.right,Direction.left,Within,turn,move,
      src,dst,dye,choose,depart] at hv hw ⊢ <;> omega

theorem second (h v i j c : Bool) (hij : (i && j) = false) :
    (!(decide (turn c (depart h i j) = .south) != v)) =
      if j then !dye h v c else dye h v c != i := by
  cases h <;> cases v <;> cases i <;> cases j <;> cases c <;>
    (first | contradiction | rfl)

end LangtonsAnt.Loom
