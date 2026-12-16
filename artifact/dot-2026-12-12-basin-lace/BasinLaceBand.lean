import BasinOctReport
import BasinLaceMoat

/-!
# Average rates before the full eight-block horizon

Here w is the width up to the first arrival and q is the desired
average. A root is not accepted unless every entry from every
retained row is verified, with all real queries to the west of X+w.
-/
namespace LangtonsAnt.Basin.Lace
open Oct

def Repay (f : Int → Nat) (X : Int) (w q : Nat) :=
  ∃ k : Nat, 1≤k ∧ k≤w ∧ q*k≤cash f X k

def walk (root : Tree) (r w q j : Nat) : Nat → Nat → Nat → Point → Direction → Bool
  | 0, m, u, p, _ =>
    if p.1<0 then root.find m u
    else if p.1=0 ∧ (p.2<0 ∨ (r:Int)≤p.2) then true
    else decide (j<w ∧ q*(j+1)≤r+census u j)
  | k+1, m, u, p, d =>
    decide (room p ∧ p.1<(w:Int)) &&
      let i := cell p
      let e := turn (m.testBit i) d
      walk root r w q j k (m ^^^ 2^i) (u ||| 2^i) (move p e) e

def accepts (root : Tree) (r w q : Nat) (a : Int) (m u program : Nat) :=
  (List.range r).all fun i =>
    if (i:Int)%2=a then
      let code := program >>> (11*(i/2))
      walk root r w q (code%8) ((code/8)%256) m u (0,(i:Int)) .east
    else true

def verify (root : Tree) (r w q : Nat) (a : Int) : Tree → Bool
  | .row m u program => accepts root r w q a m u program
  | .fork _ l b => verify root r w q a l && verify root r w q a b

def Closed (r w q : Nat) : Prop :=
  ∀ a : Int, 0≤a → a≤1 → ∃ root : Tree, root.find 0 0=true ∧ verify root r w q a root=true

variable {root l g : Tree} {r w q k m u z : Nat} {a y : Int}

theorem combine (hl : verify root r w q a l=true) (hg : verify root r w q a g=true) (z : Nat) :
    verify root r w q a (.fork z l g)=true :=
  by rw [verify,hl,hg]; rfl

theorem verify.lookup (hv : verify root r w q a g=true) (hf : g.find m u=true) :
    ∃ program, accepts root r w q a m u program=true := by
  induction g with
  | row b v word =>
    simp only [Tree.find,Bool.and_eq_true,beq_iff_eq] at hf
    rw [hf.1,hf.2]
    exact ⟨word,hv⟩
  | fork p l b ih1 ih2 =>
    rw [verify,Bool.and_eq_true] at hv
    rw [Tree.find] at hf
    split at hf
    · exact ih1 hv.1 hf
    · exact ih2 hv.2 hf

theorem launch (hv : verify root r w q a root=true) (hf : root.find m u=true)
    (hp : y%2=a) (hh : 0≤y ∧ y<r) :
    ∃ k j, j≤7 ∧ walk root r w q j k m u (0,y) .east=true := by
  obtain ⟨word,hw⟩ := verify.lookup hv hf
  simp only [accepts,List.all_eq_true,List.mem_range] at hw
  have hi := hw y.toNat (by omega)
  rw [show (y.toNat:Int)=y by omega,ite_eq_left hp] at hi
  exact ⟨_,_,by omega,hi⟩


end LangtonsAnt.Basin.Lace
