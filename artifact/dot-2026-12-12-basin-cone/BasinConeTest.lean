import BasinConeCorner
import BasinOctTree

/-!
# A forbidden edge across a fresh cut

A certificate row stores the ink and the set of previously queried
sites. A 12-bit instruction gives a number of transitions and,
optionally, a witness height (offset +3) in the current column. It
can justify termination only by a genuine row return, a forbidden
cut height, or two poses more than w apart in one column.
-/
namespace LangtonsAnt.Basin.Cone
open Oct Grid

def base (w : Nat) (q : Bool) (y : Int) := if q then -y-w else y

def gate (w : Nat) (q : Bool) (a : Int) : Prop := if q then a≤(w:Int)-3 else 3≤a
instance (w : Nat) (q : Bool) (a : Int) : Decidable (gate w q a) :=
  by unfold gate;split <;> infer_instance

def tag (w : Nat) (q : Bool) : Int := if q then ((w:Int)-1)%2 else 0

def test (w : Nat) (j u : Nat) (p : Point) : Bool :=
  let v := (p.1,(j:Int)-3)
  decide (room v ∧ (w:Int)<(v.2-p.2).natAbs) && u.testBit (cell v)

def walk (root : Tree) (w : Nat) (q : Bool) (j : Nat) :
    Nat → Nat → Nat → Point → Direction → Bool
  | 0, m, u, p, _ =>
    if p.1<0 then
      if p.1= -1 ∧ ¬gate w q p.2 then true else root.find m u
    else if p.1=0 ∧ (p.2<0 ∨ (w:Int)<p.2) then true
    else test w j u p
  | k+1, m, u, p, d =>
    decide (room p) &&
      let i := cell p
      let e := turn (m.testBit i) d
      walk root w q j k (m ^^^ 2^i) (u ||| 2^i) (move p e) e

def accepts (root : Tree) (w : Nat) (q : Bool) (m u program : Nat) : Bool :=
  (List.range (w+1)).all fun i =>
    if (i:Int)%2=tag w q ∧ gate w q i then
      let code := program >>> (12*(i/2))
      walk root w q (code%16) ((code/16)%256) m u (0,(i:Int)) .east
    else true

def verify (root : Tree) (w : Nat) (q : Bool) : Tree → Bool
  | .row m u program => accepts root w q m u program
  | .fork _ l b => verify root w q l && verify root w q b

def Closed (w : Nat) (q : Bool) : Prop :=
  ∃ root : Tree, root.find 0 0=true ∧ verify root w q root=true

def Checked := ∀ q, Closed 8 q

variable {root l g : Tree} {w k m u z : Nat} {q : Bool} {y : Int}

theorem combine (hl : verify root w q l=true) (hg : verify root w q g=true) (z : Nat) :
    verify root w q (.fork z l g)=true :=
  by rw [verify,hl,hg]; rfl

theorem verify.lookup (hv : verify root w q g=true) (hf : g.find m u=true) :
    ∃ program, accepts root w q m u program=true := by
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

theorem launch (hv : verify root w q root=true) (hf : root.find m u=true)
    (hp : y%2=tag w q) (hh : 0≤y ∧ y≤w) (hg : gate w q y) :
    ∃ k j, walk root w q j k m u (0,y) .east=true := by
  obtain ⟨z,hz⟩ := verify.lookup hv hf
  simp only [accepts,List.all_eq_true,List.mem_range] at hz
  have hi := hz y.toNat (by omega)
  rw [show (y.toNat:Int)=y by omega,ite_eq_left (And.intro hp hg)] at hi
  exact ⟨_,_,hi⟩

end LangtonsAnt.Basin.Cone
