import SnowTwinJoin

/-!
# Two signed mirrors in diagonal coordinates

The diagonal mirror puts the second arm strictly in front of the
first. The axial mirror puts it on the side of the first coil,
using the one-step gap in the integer lattice.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin

def image (a b : Bool) (A B z : Point) : Point :=
  if a then
    if b then (A.1-(z.2-B.2),A.2-(z.1-B.1))
    else (A.1+(z.2-B.2),A.2+(z.1-B.1))
  else
    if b then (A.1+(z.1-B.1),A.2-(z.2-B.2))
    else (A.1-(z.1-B.1),A.2+(z.2-B.2))

def facing (a b : Bool) : Direction → Direction
  | .north => if a then east b else north b
  | .south => if a then east (!b) else north (!b)
  | .east => if a then north b else east (!b)
  | .west => if a then north (!b) else east b

def mirror (a b : Bool) (A B : Point) : Mirror where
  f := image a b A B
  rev := facing a b
  inj := by
    intro x y h
    apply Prod.ext <;> cases a <;> cases b <;> simp [image] at h ⊢ <;> omega
  back := by
    intro z h
    cases a <;> cases b <;> cases h <;> simp [image,facing,east,north,move] <;> omega
  switched := by
    intro c h
    cases a <;> cases b <;> cases c <;> cases h <;> rfl

def diagonal (d e : Bool) (A B : Point) := mirror true (d==e) A B
def axial (d e : Bool) (A B : Point) := mirror false (d==e) (move A (north (!d))) B

theorem diag_center (d e : Bool) (A B : Point) : (diagonal d e A B).f B=A := by
  cases d <;> cases e <;> simp [diagonal,mirror,image]

theorem diag_face (d e : Bool) (A B : Point) :
    turn false (north d)=(diagonal d e A B).rev (north e) := by
  cases d <;> cases e <;> rfl

theorem diag_u (d e : Bool) (A B z : Point) :
    u d ((diagonal d e A B).f z)=u d A+u e B-u e z := by
  cases d <;> cases e <;> simp [diagonal,mirror,image,u] <;> omega

theorem axis_center (d e : Bool) (A B : Point) :
    move ((axial d e A B).f B) (north d)=A := by
  cases d <;> cases e <;> simp [axial,mirror,image,north,move]

theorem axis_face (d e : Bool) (A B : Point) :
    north d=(axial d e A B).rev (north e) := by
  cases d <;> cases e <;> rfl

theorem axis_v (d e : Bool) (A B z : Point) :
    v d ((axial d e A B).f z)=v d A+1+u e z-u e B := by
  cases d <;> cases e <;> simp [axial,mirror,image,north,move,u,v] <;> omega

#print axioms mirror
#print axioms diag_u
#print axioms axis_v
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
