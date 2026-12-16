import BasinStraitBlock
import BasinStraitStatic

/-!
# Return-tree interpreter for a ten-unit axial cap

The plan format is shared with Channel, but lookup admits level
10 as a departure. Program cells have 20 bits per launch height:
the low nine select a termination and the next eleven the length.
Selectors below 416 cite ordinary seen-site slots; 416 cites the
profile's static extra contacts and 417 a repeated corner ink.
Larger selectors use a return menu or a forbidden entry level.
-/
namespace LangtonsAnt.Basin.Strait
open Cape.Channel (Plan key rank sheet room pixel warm fill seed)

def lookup : Plan → Nat → Nat → Bool → Int → Bool
  | .row k v d g _, m, u, b, h =>
    m==k && u==v && b==d && decide (0≤h ∧ h<11) && g.testBit h.toNat
  | .fork p l r, m, u, b, h =>
    if key m u b < p then lookup l m u b h else lookup r m u b h

def far (z p : Point) : Bool :=
  decide ((z.1=p.1 ∧ 11≤(p.2-z.2).natAbs) ∨ (z.2=p.2 ∧ 11≤(p.1-z.1).natAbs))

def collision (j u : Nat) (p : Point) : Bool :=
  let z := pixel j
  decide (sheet z) && u.testBit (Cape.Channel.slot z) && far z p

def stop (q watch : Bool) (mode : Shape) (root : Plan) (b : Bool)
    (j m u : Nat) (p : Point) (d : Direction) : Bool :=
  if j<416 then collision j u p
  else if j=416 then (extra q mode).any fun z => far z p
  else if j=417 then decide (p=(0,rank q 0)) && m.testBit (Cape.Channel.slot p)
  else if p.1<0 then
    decide (p.1= -1 ∧ d=.west) &&
      (if p.2∈exits q mode then
        (options q mode b p.2).all fun z => lookup root m (warm watch u p) z.2 z.1
       else true)
  else decide (p.1=0 ∧ (rank q p.2<0 ∨ 10<rank q p.2))

def walk (q watch : Bool) (mode : Shape) (root : Plan) (b : Bool) (j : Nat) :
    Nat → Nat → Nat → Point → Direction → Bool
  | 0, m, u, p, d => stop q watch mode root b j m u p d
  | k+1, m, u, p, d =>
    decide (room p) &&
      let a := Cape.Channel.slot p
      let e := turn (m.testBit a) d
      walk q watch mode root b j k (m ^^^ 2^a) (fill u p) (move p e) e

def accepts (q watch : Bool) (mode : Shape) (root : Plan) (m u : Nat)
    (b : Bool) (g program : Nat) : Bool :=
  (List.range 11).all fun h =>
    if g.testBit h then
      let code := program >>> (20*h)
      walk q watch mode root b (code%512) ((code/512)%2048)
        m (warm watch u (-1,h)) (0,h) .east
    else true

def verify (q watch : Bool) (mode : Shape) (root : Plan) : Plan → Bool
  | .row m u b g program => accepts q watch mode root m u b g program
  | .fork _ l r => verify q watch mode root l && verify q watch mode root r

def starts (q : Bool) (mode : Shape) (root : Plan) :=
  (initial q mode).all fun h => lookup root 0 (seed q .plain) false h

def Closed (q : Bool) (mode : Shape) : Prop :=
  ∃ watch root, starts q mode root=true ∧ verify q watch mode root root=true

def PairChecked (q : Bool) : Prop := Closed q .vacant ∧ Closed q .single

variable {q watch b : Bool} {mode : Shape} {root l r tree : Plan}
  {m u : Nat} {h : Int}

theorem combine (hl : verify q watch mode root l=true)
    (hr : verify q watch mode root r=true) (p : Nat) :
    verify q watch mode root (.fork p l r)=true := by rw [verify,hl,hr];rfl

theorem launch (hv : verify q watch mode root tree=true) (hf : lookup tree m u b h=true) :
    ∃ j k, walk q watch mode root b j k m (warm watch u (-1,h)) (0,h) .east=true := by
  induction tree with
  | row a v d g w =>
    simp only [lookup,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,hh⟩,hg⟩ := hf
    simp only [verify,accepts,List.all_eq_true,List.mem_range] at hv
    have hi := hv h.toNat (by omega)
    rw [ite_eq_left hg] at hi
    simp only [show (h.toNat:Int)=h by omega] at hi
    exact ⟨_,_,hi⟩
  | fork p l r ih₁ ih₂ =>
    rw [verify,Bool.and_eq_true] at hv
    rw [lookup] at hf
    split at hf
    · exact ih₁ hv.1 hf
    exact ih₂ hv.2 hf

end LangtonsAnt.Basin.Strait
