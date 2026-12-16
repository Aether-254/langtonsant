import BasinOctCensus

/-!
# Touched-mask interpreter

A row stores an ink mask, a footprint mask and a packed list of
launch instructions. Each eleven-bit instruction suggests a number
of steps (high eight bits) and a count of additional columns to use
(low three bits). These are untrusted witnesses. An instruction can
succeed only by returning west to a listed row with both masks exact,
leaving the allowed cut band, or paying for a whole block. Searching
the tree is one-sided: no sortedness or completeness is presumed.
-/
namespace LangtonsAnt.Basin.Oct

inductive Tree where
  | row (m u program : Nat)
  | fork (pivot : Nat) (left right : Tree)

def Tree.find : Tree → Nat → Nat → Bool
  | .row b v _, m, u => m==b && u==v
  | .fork z l r, m, u => if m<z then l.find m u else r.find m u

/-- A shorter clearance suffices to pay from the six-height band. -/
def horizon (r : Nat) : Int := if r=6 then 9 else 12

def window (r : Nat) (p : Point) := 0≤p.1 ∧ p.1<horizon r ∧ -3≤p.2 ∧ p.2≤12
instance (r : Nat) (p : Point) : Decidable (window r p) := by unfold window;infer_instance

def walk (root : Tree) (r j : Nat) : Nat → Nat → Nat → Point → Direction → Bool
  | 0, m, u, p, _ =>
    if p.1<0 then root.find m u
    else if p.1=0 ∧ (p.2<0 ∨ (r:Int)≤p.2) then true
    else decide (8*(j+1)≤r+census u j)
  | k+1, m, u, p, d =>
    decide (window r p) &&
      let i := cell p
      let e := turn (m.testBit i) d
      walk root r j k (m ^^^ 2^i) (u ||| 2^i) (move p e) e

def accepts (root : Tree) (r : Nat) (a : Int) (m u program : Nat) :=
  (List.range r).all fun i =>
    if (i:Int)%2=a then
      let code := program >>> (11*(i/2))
      walk root r (code%8) ((code/8)%256) m u (0,(i:Int)) .east
    else true

def verify (root : Tree) (r : Nat) (a : Int) : Tree → Bool
  | .row m u program => accepts root r a m u program
  | .fork _ l b => verify root r a l && verify root r a b

def Closed (r : Nat) : Prop :=
  ∀ a : Int, 0≤a → a≤1 → ∃ root : Tree, root.find 0 0=true ∧ verify root r a root=true

def Keep (s : State) (N : Nat) (X Y : Int) (root : Tree) (b : Board) :=
  ∃ m u, root.find m u=true ∧ plane (view b X Y) m ∧ Paid s N X Y u

variable {root l g : Tree} {r k m u z : Nat} {a y : Int}

theorem combine (hl : verify root r a l=true) (hg : verify root r a g=true) (z : Nat) :
    verify root r a (.fork z l g)=true :=
  by rw [verify,hl,hg]; rfl

theorem verify.lookup (hv : verify root r a g=true) (hf : g.find m u=true) :
    ∃ program, accepts root r a m u program=true := by
  induction g with
  | row b v w =>
    simp only [Tree.find,Bool.and_eq_true,beq_iff_eq] at hf
    rw [hf.1,hf.2]
    exact ⟨w,hv⟩
  | fork p l b ih1 ih2 =>
    rw [verify,Bool.and_eq_true] at hv
    rw [Tree.find] at hf
    split at hf
    · exact ih1 hv.1 hf
    · exact ih2 hv.2 hf

theorem launch (hv : verify root r a root=true) (hf : root.find m u=true)
    (hp : y%2=a) (hh : 0≤y ∧ y<r) :
    ∃ k j, j≤7 ∧ walk root r j k m u (0,y) .east=true := by
  obtain ⟨w,hw⟩ := verify.lookup hv hf
  simp only [accepts,List.all_eq_true,List.mem_range] at hw
  have hi := hw y.toNat (by omega)
  rw [show (y.toNat:Int)=y by omega,ite_eq_left hp] at hi
  exact ⟨_,_,by omega,hi⟩

end LangtonsAnt.Basin.Oct
