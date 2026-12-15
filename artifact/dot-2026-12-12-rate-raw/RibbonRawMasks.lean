import RibbonRawTransfer

/-!
# Two more sparse tests on the same six-column projection

Four black/white constraints suffice at depths nine and eleven.
The alternative at depth five requires nineteen constraints. These
are sufficient conditions for forced short paths, not an assertion
that every nonstandard projection takes one of those paths.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {f : Chart} {H D M Z X Y : Nat} {l : Entry.Memory}

theorem landing_axes (hf : f.perp) (hs : f.positive=true)
    {D : Nat} (hd : s.dir=f.d) (hu : f.u s.pos=1) (hv : f.v s.pos=D) (p : Point) :
    f.u (cell s p)=1-p.1 ∧ f.v (cell s p)=↑D-p.2 := by
  obtain ⟨d,e,A,B⟩ := f
  cases d <;> cases e <;> first
    | exact False.elim (hf rfl)
    | simp [Chart.positive,Direction.left] at hs <;>
      simp [Chart.u,Chart.v,along,cell,hd,rotatePoint,inverseRotation,subPoint,
        eastward] at hu hv ⊢ <;> omega

def pin (D M Z : Nat) (p : Point) (c : Bool) : Bool :=
  let u := 1-p.1
  let v := (↑D:Int)-p.2
  decide ((v<0 ∧ c=false) ∨
    (0≤u ∧ u<6 ∧ 0≤v ∧ v<32 ∧
     M.testBit (atCell u.toNat v.toNat)=true ∧
     Z.testBit (atCell u.toNat v.toNat)=c))

def frame (l : Entry.Memory) : Entry.Trace := ⟨(0,0),.east,l⟩

theorem inspect (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=D)
    (hb : Blank s f) (hg : agrees s f 6 H X Y)
    (hc : M &&& X = Z) (check : l.all (fun r => pin D M Z r.1 r.2)=true) :
    (frame l).Holds (view s) := by
  obtain ⟨hp,he,hw⟩ := view_spec s
  refine ⟨hp.symm,he.symm,?_⟩
  intro p
  change (view s).board p ∈ Entry.options l p
  rw [hw,Entry.options]
  obtain ⟨hx,hy⟩ := landing_axes hf hs hd hu hv p
  cases hz : l.lookup p with
  | none =>
    by_cases ha : 0≤p.1
    · simp [ha,hb _ (.inl (by omega) : f.u (cell s p)≤1 ∨ f.v (cell s p)<0)]
    cases h' : s.board (cell s p) <;> simp [ha]
  | some c =>
    obtain ⟨_,_,hl,_⟩ := List.lookup_eq_some_iff.mp hz
    have hm : (p,c)∈l := by rw [hl];simp
    have ht := List.all_eq_true.mp check (p,c) hm
    simp only [pin,decide_eq_true_eq] at ht
    change s.board (cell s p)∈[c]
    rw [List.mem_singleton]
    rcases ht with ⟨hv',rfl⟩|⟨hu1,hu2,hv1,hv2,hm',hc'⟩
    · exact hb _ (.inr (by omega))
    let a := (1-p.1).toNat
    let b := (↑D-p.2).toNat
    have hh := (hg (cell s p) a b (by unfold a;omega) (by unfold b;omega)
      (by unfold a;omega) (by unfold b;omega)).1 (by unfold a;omega)
    rw [←hc, Nat.testBit_and,hm',Bool.true_and] at hc'
    exact hh.trans hc'

def mask5 : Nat := 0xe0000001f00000077000000730000000000000000
def bits5 : Nat := 0x20000000c00000040000000200000000000000000

def mask9 : Nat := 0x600000006000000000000000000
def bits9 : Nat := 0x600000002000000000000000000

def mask11 : Nat := 0x1800000018000000000000000000
def bits11 : Nat := 0x1800000008000000000000000000

def cells35 : Entry.Memory := [
  ((-1,-1),false),((-1,0),true),((-2,0),false),((-2,1),false),
  ((-1,1),false),((-2,-1),true),((-3,1),false),((-3,2),true),
  ((-4,2),false),((-4,3),false),((-3,3),true),((-3,4),false),
  ((-2,4),false),((-2,3),false),((-4,4),true),((-2,5),false),
  ((-1,5),false),((-1,4),false),((-3,5),false)]

def cells10 : Entry.Memory := [
  ((-1,-1),false),((-1,0),true),((-2,0),true),((-2,-1),true)]

theorem pins5 : cells35.all (fun r => pin 5 mask5 bits5 r.1 r.2)=true := by decide +kernel

theorem pins9 : cells10.all (fun r => pin 9 mask9 bits9 r.1 r.2)=true := by decide +kernel

theorem pins11 : cells10.all (fun r => pin 11 mask11 bits11 r.1 r.2)=true := by decide +kernel

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.landing_axes
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.inspect
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.pins5
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.pins9
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.pins11
