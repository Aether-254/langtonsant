import RibbonProject

/-!
# The 23 observed western cells forcing the phase-95 block

The arrival is at u=1,v=5, facing d. In a positive chart the two
open half-planes already known to be white handle every query except
the 23 specified sites. No other cells in the stored strips are used.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def filterMask : Nat := 0x180000007f0000007f0000007f0000000000000000
def wanted : Nat := 0x180000000f0000003a0000002c0000000000000000

def stencil (pos : Bool) (D X _ : Nat) : Bool :=
  pos && Nat.beq D 5 && Nat.beq (Nat.land filterMask X) wanted

def pins : Entry.Memory := [
  ((-1,-1),false),((-1,0),true),((-2,0),true),((-2,-1),false),
  ((-3,-1),false),((-3,0),false),((-1,1),false),((-1,2),true),
  ((-2,2),true),((-2,1),true),((-2,3),false),((-1,3),true),
  ((-1,4),false),((-2,4),true),((-1,5),false),((-1,6),false),
  ((-2,6),false),((-2,7),false),((-1,7),false),((-2,5),false),
  ((-3,5),true),((-3,4),true),((-3,3),true),((-3,2),true),
  ((-3,6),false),((-4,2),true),((-4,1),true),((-3,1),false)]

def arcWord := (List.range 104).map fun i => Stencil.word.testBit ((95+i)%104)

def datum (p : Point) (c : Bool) : Bool :=
  let u := 1-p.1
  let v := 5-p.2
  decide ((v<0 ∧ c=false) ∨
    (0≤u ∧ u<6 ∧ 0≤v ∧ v<32 ∧
     filterMask.testBit (atCell u.toNat v.toNat)=true ∧
     wanted.testBit (atCell u.toNat v.toNat)=c))

def observer : Entry.Trace := ⟨(0,0),.east,pins⟩

theorem pin_values : pins.all (fun a => datum a.1 a.2)=true := by decide +kernel

set_option maxRecDepth 8192 in
theorem turns : observer.fixes arcWord=true := by decide +kernel

variable {s : State} {f : Chart} {H D X Y : Nat}

theorem front_axes (hf : f.perp) (hs : f.positive=true)
    (hd : s.dir=f.d) (hu : f.u s.pos=1) (hv : f.v s.pos=5) (p : Point) :
    f.u (cell s p)=1-p.1 ∧ f.v (cell s p)=5-p.2 := by
  obtain ⟨d,e,A,B⟩ := f
  cases d <;> cases e <;> first
    | exact False.elim (hf rfl)
    | simp [Chart.positive,Direction.left] at hs <;>
      simp [Chart.u,Chart.v,along,cell,hd,rotatePoint,inverseRotation,subPoint,
        eastward] at hu hv ⊢ <;> omega

theorem observed (hf : f.perp) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=D)
    (hb : Blank s f) (hg : agrees s f 6 H X Y)
    (ht : stencil f.positive D X Y=true) :
    observer.Holds (view s) := by
  simp only [stencil,Bool.and_eq_true,Nat.beq_eq,Nat.land_eq] at ht
  obtain ⟨⟨hs,hr⟩,hc⟩ := ht
  subst D
  obtain ⟨hp,he,hw⟩ := view_spec s
  refine ⟨hp.symm,he.symm,?_⟩
  intro p
  change (view s).board p ∈ Entry.options pins p
  rw [hw,Entry.options]
  obtain ⟨hx,hy⟩ := front_axes hf hs hd hu hv p
  cases hz : pins.lookup p with
  | none =>
    by_cases ha : 0≤p.1
    · simp [ha,hb _ (.inl (by omega) : f.u (cell s p)≤1 ∨ f.v (cell s p)<0)]
    cases h' : s.board (cell s p) <;> simp [ha]
  | some c =>
    obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp hz
    have hm : (p,c)∈pins := by rw [hl];simp
    have ht := List.all_eq_true.mp pin_values (p,c) hm
    simp only [datum,decide_eq_true_eq] at ht
    change s.board (cell s p)∈[c]
    rw [List.mem_singleton]
    rcases ht with ⟨hv',rfl⟩|⟨hu1,hu2,hv1,hv2,hm',hc'⟩
    · exact hb _ (.inr (by omega))
    let a := (1-p.1).toNat
    let b := (5-p.2).toNat
    have hh := (hg (cell s p) a b (by unfold a;omega) (by unfold b;omega)
      (by unfold a;omega) (by unfold b;omega)).1 (by unfold a;omega)
    rw [←hc, Nat.testBit_and,hm',Bool.true_and] at hc'
    exact hh.trans hc'

theorem sealed_block (hf : f.perp) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=D)
    (hb : Blank s f) (hg : agrees s f 6 H X Y)
    (ht : stencil f.positive D X Y=true) :
    ∀ i<104, readColor s i=standardColor (95+i) := by
  have hh := (observed hf hd hu hv hb hg ht).fixed turns
  rw [view_word,Entry.reads,arcWord,List.length_map,List.length_range] at hh
  intro i hi
  have hm := congrArg (fun l : List Bool => l[i]?) hh
  rw [standardColor_eq_certifiedColor,Stencil.bits]
  simpa only [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq] using hm

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.pin_values
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.turns
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.observed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.sealed_block
