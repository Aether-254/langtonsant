import BasinChannelStencil

/-!
# Executable excursion checker, independent of any table generator

Each row has exact ink m, evidence mask u, a spent bit b, a set g
of eligible physical departure heights, and a launch program. Bits
20h through 20h+19 of the program encode one instruction: low nine
bits give a possible conflicting slot, higher eleven give the number
of steps. A slot ≥416 requests a normal stop (west return, forbidden
cut height, or the absent endpoint). On a return the checker must
find every eligible entry/bit successor with both masks equal.
-/
namespace LangtonsAnt.Basin.Cape.Channel

inductive Plan where
  | row (m u : Nat) (b : Bool) (g program : Nat)
  | fork (pivot : Nat) (left right : Plan)

def key (m u : Nat) (b : Bool) := (m <<< 417) + (u <<< 1) + (if b then 1 else 0)

def Plan.find : Plan → Nat → Nat → Bool → Int → Bool
  | .row k v d g _, m, u, b, h =>
    m==k && u==v && b==d && decide (0≤h ∧ h<10) && g.testBit h.toNat
  | .fork p l r, m, u, b, h =>
    if key m u b < p then l.find m u b h else r.find m u b h

def collision (j u : Nat) (p : Point) : Bool :=
  let z := pixel j
  decide (sheet z ∧ ((z.1=p.1 ∧ 10≤(p.2-z.2).natAbs) ∨
    (z.2=p.2 ∧ 10≤(p.1-z.1).natAbs))) && u.testBit (slot z)

def stop (q watch : Bool) (mode : Mode) (root : Plan) (b : Bool)
    (j m u : Nat) (p : Point) (d : Direction) : Bool :=
  if j<416 then collision j u p
  else if p.1<0 then
    decide (p.1= -1 ∧ d=.west) &&
      (if p.2∈exits q then
        (options q b p.2).all fun z => root.find m (warm watch u p) z.2 z.1
       else true)
  else if p.1=0 ∧ (p.2<0 ∨ 9<p.2) then true
  else missing q mode p

def walk (q watch : Bool) (mode : Mode) (root : Plan) (b : Bool) (j : Nat) :
    Nat → Nat → Nat → Point → Direction → Bool
  | 0, m, u, p, d => stop q watch mode root b j m u p d
  | k+1, m, u, p, d =>
    decide (room p) &&
      let a := slot p
      let e := turn (m.testBit a) d
      walk q watch mode root b j k (m ^^^ 2^a) (fill u p) (move p e) e

def accepts (q watch : Bool) (mode : Mode) (root : Plan) (m u : Nat)
    (b : Bool) (g program : Nat) : Bool :=
  (List.range 10).all fun h =>
    if g.testBit h then
      let code := program >>> (20*h)
      walk q watch mode root b (code%512) ((code/512)%2048)
        m (warm watch u (-1,h)) (0,h) .east
    else true

def verify (q watch : Bool) (mode : Mode) (root : Plan) : Plan → Bool
  | .row m u b g program => accepts q watch mode root m u b g program
  | .fork _ l r => verify q watch mode root l && verify q watch mode root r

def starts (q : Bool) (mode : Mode) (root : Plan) :=
  (initial q).all fun h => root.find 0 (seed q mode) false h

def Closed (q : Bool) (mode : Mode) : Prop :=
  ∃ watch root, starts q mode root=true ∧ verify q watch mode root root=true

def Checked (q : Bool) : Prop :=
  Closed q .plain ∨ (Closed q .high ∧ Closed q .low)

variable {q watch b : Bool} {mode : Mode} {root l r tree : Plan}
  {m u : Nat} {h : Int}

theorem combine (hl : verify q watch mode root l=true)
    (hr : verify q watch mode root r=true) (p : Nat) :
    verify q watch mode root (.fork p l r)=true := by rw [verify,hl,hr];rfl

theorem launch (hv : verify q watch mode root tree=true) (hf : tree.find m u b h=true) :
    ∃ j k, walk q watch mode root b j k m (warm watch u (-1,h)) (0,h) .east=true := by
  induction tree with
  | row a v d g w =>
    simp only [Plan.find,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,hh⟩,hg⟩ := hf
    simp only [verify,accepts,List.all_eq_true,List.mem_range] at hv
    have hi := hv h.toNat (by omega)
    rw [ite_eq_left hg] at hi
    simp only [show (h.toNat:Int)=h by omega] at hi
    exact ⟨_,_,hi⟩
  | fork p l r ih₁ ih₂ =>
    rw [verify,Bool.and_eq_true] at hv
    rw [Plan.find] at hf
    split at hf
    · exact ih₁ hv.1 hf
    exact ih₂ hv.2 hf

end LangtonsAnt.Basin.Cape.Channel
