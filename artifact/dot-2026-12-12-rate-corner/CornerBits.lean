import CornerCone

/-!
# Partial assignments on the moving corner
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

/-- Row-major indexing, with a one-cell margin on the growing sides. -/
def point (X Y : Int) (j : Nat) : Point := (X+1-↑(j%16),Y-1+↑(j/16))

theorem point_inj {X Y : Int} {i j : Nat} (h : point X Y i=point X Y j) : i=j := by
  simp only [point,Prod.mk.injEq] at h
  omega

structure Cube where
  z : Nat
  o : Nat

def Cube.mask (a : Cube) (c : Bool) := if c then a.o else a.z

def Fits (X Y : Int) (f : Board) (a : Cube) : Prop :=
  ∀ j c, (a.mask c).testBit j=true → f (point X Y j)=c

def blank : Cube := ⟨0,0⟩

def mark (j : Nat) (c : Bool) : Cube := if c then ⟨0,1<<<j⟩ else ⟨1<<<j,0⟩

/-- Left-biased override. No assertion is made about the unmarked cells. -/
def overlay (a b : Cube) : Cube :=
  ⟨a.z ||| (b.z ^^^ (b.z &&& a.o)),a.o ||| (b.o ^^^ (b.o &&& a.z))⟩

def compatible (a b : Cube) : Bool := a.z &&& b.o == 0 && a.o &&& b.z == 0

variable {X Y : Int} {f : Board} {a b : Cube} {j : Nat} {c : Bool}

theorem fits_blank : Fits X Y f blank := by
  intro j c h
  cases c <;> simp [blank,Cube.mask] at h

theorem mark_bit {i : Nat} {d : Bool} :
    ((mark j c).mask d).testBit i=true ↔ j=i ∧ c=d := by
  cases c <;> cases d <;> simp [mark,Cube.mask,Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem overlay_bit :
    ((overlay a b).mask c).testBit j=true ↔
    (a.mask c).testBit j=true ∨ ((b.mask c).testBit j=true ∧ (a.mask (!c)).testBit j=false) := by
  cases c <;>
    simp only [Cube.mask,overlay,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,
      ite_false,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and] <;>
    cases a.z.testBit j <;> cases a.o.testBit j <;>
    cases b.z.testBit j <;> cases b.o.testBit j <;> decide

theorem fits_mark (h : f (point X Y j)=c) : Fits X Y f (mark j c) := by
  intro i d hh
  obtain ⟨rfl,rfl⟩ := mark_bit.mp hh
  exact h

theorem Fits.overlay (ha : Fits X Y f a) (hb : Fits X Y f b) :
    Fits X Y f (Corner.overlay a b) := by
  intro i d hh
  rcases overlay_bit.mp hh with h|h
  · exact ha i d h
  exact hb i d h.1

private theorem disjoint (ha : Fits X Y f a) (hb : Fits X Y f b) :
    a.z &&& b.o = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff,ne_eq,Bool.and_eq_true]
  rintro ⟨h,k⟩
  have e := (ha i false h).symm.trans (hb i true k)
  contradiction

theorem Fits.compatible (ha : Fits X Y f a) (hb : Fits X Y f b) :
    Corner.compatible a b=true := by
  simp only [Corner.compatible,Bool.and_eq_true,beq_iff_eq]
  exact ⟨disjoint ha hb,(Nat.and_comm ..).trans (disjoint hb ha)⟩

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.point_inj
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.overlay_bit
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Fits.overlay
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Fits.compatible
