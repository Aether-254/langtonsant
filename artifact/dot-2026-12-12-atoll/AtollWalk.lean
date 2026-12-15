import RankedShape

/-!
# A sparse lane-cycle checker

One letter records the two transits and the number of other incident
white visits on each side of a seam. The high row is shifted forward
by one lane. Adjacent letters therefore determine all four port counts
of one intervening cell. A missing run of lanes contributes copies
of the zero letter and can always be shortened to a single zero.

The recursion spends a unit of fuel only on nonempty letters. Its
complexity depends on the charged tokens, not on the winding.
-/
namespace LangtonsAnt.OddTransit.Atoll
open RankPorts (laneOK)

structure Letter where
  a : Nat
  b : Nat
  e : Nat
  c : Nat
  d : Nat
  f : Nat
deriving Repr, DecidableEq

namespace Letter
def nil : Letter := ⟨0,0,0,0,0,0⟩
def size (x : Letter) := x.a+x.b+x.e+x.c+x.d+x.f
def add (x y : Letter) : Letter :=
  ⟨x.a+y.a,x.b+y.b,x.e+y.e,x.c+y.c,x.d+y.d,x.f+y.f⟩
def sub (x y : Letter) : Letter :=
  ⟨x.a-y.a,x.b-y.b,x.e-y.e,x.c-y.c,x.d-y.d,x.f-y.f⟩

def options (r : Letter) : List Letter :=
  (List.range (r.a+1)).flatMap fun a =>
  (List.range (r.b+1)).flatMap fun b =>
  (List.range (r.e+1)).flatMap fun e =>
  (List.range (r.c+1)).flatMap fun c =>
  (List.range (r.d+1)).flatMap fun d =>
  (List.range (r.f+1)).flatMap fun f =>
  [⟨a,b,e,c,d,f⟩]

def total : List Letter → Letter
  | [] => nil
  | x::xs => x.add (total xs)

theorem options_add (x y : Letter) : x∈(x.add y).options := by
  simp only [options,List.mem_flatMap,List.mem_range]
  exact ⟨x.a,by simp [add];omega,x.b,by simp [add];omega,x.e,by simp [add];omega,
    x.c,by simp [add];omega,x.d,by simp [add];omega,x.f,by simp [add];omega,by simp⟩

theorem sub_add (x y : Letter) : (x.add y).sub x=y := by
  simp [add,sub]

theorem size_add (x y : Letter) : (x.add y).size=x.size+y.size := by
  simp only [add,size]
  omega

theorem nil_iff (x : Letter) : x.size=0 ↔ x=nil := by
  cases x
  simp [size,nil,and_assoc]

theorem nil_add (x : Letter) : nil.add x=x := by simp [add,nil]
end Letter

structure Flags where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  lo : Bool
  hi : Bool
deriving Repr, DecidableEq

namespace Flags

def left (m : Flags) (x : Letter) :=
  (if m.a then x.a else 0)+(if m.b then x.b else 0)+x.e

def right (m : Flags) (x : Letter) :=
  (if m.c then x.c else 0)+(if m.d then x.d else 0)+x.f

def line (p : Bool) (i j : Nat) :=
  if p then i==j else i==0 || j==0

def step (m : Flags) (x y : Letter) :=
  line m.lo x.b y.a && line m.hi x.d y.c &&
  laneOK true (m.left y+y.a) (m.left x+x.b) (m.right x+x.d) (m.right y+y.c)

def gap (m : Flags) (x y : Letter) :=
  m.step x y || (m.step x .nil && m.step .nil y)

def clean (m : Flags) (goal : Letter) : Nat → Letter → Letter → Bool
  | 0, _, _ => false
  | n+1, last, rem =>
    if rem.size=0 then !(m.gap last goal)
    else rem.options.all fun y =>
      y.size==0 || !(m.gap last y) || m.clean goal n y (rem.sub y)

def safe (m : Flags) (pool : Letter) :=
  pool.options.all fun y => !(y.a==1) || m.clean y pool.size y (pool.sub y)

def tour (m : Flags) (goal : Letter) : Letter → List Letter → Prop
  | x, [] => m.gap x goal=true
  | x, y::ys => m.gap x y=true ∧ m.tour goal y ys

theorem bridge {m : Flags} {x y : Letter} (hx : m.gap x .nil=true)
    (hy : m.gap .nil y=true) : m.gap x y=true := by
  simp only [gap,Bool.or_eq_true,Bool.and_eq_true] at *
  exact .inr ⟨hx.elim id And.left,hy.elim id And.right⟩

theorem skip {m : Flags} {x g : Letter} {ys : List Letter}
    (h : m.tour g x (.nil::ys)) : m.tour g x ys := by
  cases ys with
  | nil => exact bridge h.1 h.2
  | cons y ys => exact ⟨bridge h.1 h.2.1,h.2.2⟩

theorem cover {m : Flags} {g x : Letter} {ys : List Letter} {n : Nat}
    (h : m.tour g x ys) (hn : (Letter.total ys).size < n) :
    m.clean g n x (Letter.total ys) = false := by
  induction ys generalizing x n with
  | nil =>
    cases n
    · omega
    · simp [clean,Letter.total,Letter.nil,Letter.size,tour] at h ⊢
      exact h
  | cons y ys ih =>
    by_cases hy : y.size=0
    · replace hy := (Letter.nil_iff y).mp hy
      subst y
      rw [Letter.total,Letter.nil_add] at hn ⊢
      exact ih (skip h) hn
    rw [Letter.total,Letter.size_add] at hn
    cases n with
    | zero => omega
    | succ n =>
      have he : (y.add (Letter.total ys)).size ≠ 0 := by rw [Letter.size_add];omega
      have hh := ih h.2 (n:=n) (by omega)
      rw [Letter.total,clean,ite_eq_right he]
      apply Bool.eq_false_iff.mpr
      intro ha
      rw [List.all_eq_true] at ha
      have := ha y (Letter.options_add _ _)
      simp [hy,h.1,Letter.sub_add,hh] at this

theorem impossible {m : Flags} {g : Letter} {ys : List Letter}
    (h : m.tour g g ys) (ha : g.a=1) (hs : m.safe (g.add (Letter.total ys))=true) : False := by
  have hh := cover h (n:=(g.add (Letter.total ys)).size)
    (by rw [Letter.size_add];have : 0 < g.size := by unfold Letter.size;omega
        omega)
  rw [safe,List.all_eq_true] at hs
  have := hs g (Letter.options_add _ _)
  simp [ha,Letter.sub_add,hh] at this
end Flags

end LangtonsAnt.OddTransit.Atoll
