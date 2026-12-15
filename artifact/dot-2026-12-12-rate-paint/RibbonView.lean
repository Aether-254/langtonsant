import RibbonScan

/-!
# Pulling the next entry word back to the present two strips

In an east-facing frame based at s, a first visit to a cell fixes
its color at s. The colors used by the terminal guard are a finite
subset of these initial constraints.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def eastward : Direction → Direction
  | .north => .east
  | .east => .north
  | .south => .west
  | .west => .south

def view (s : State) : State := rotateState (eastward s.dir) (Entry.center s)

def cell (s : State) (q : Point) : Point :=
  subPoint (rotatePoint (inverseRotation (eastward s.dir)) q) (-s.pos.1,-s.pos.2)

theorem view_spec (s : State) :
    (view s).pos=(0,0) ∧ (view s).dir=.east ∧
    ∀ q, (view s).board q=s.board (cell s q) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · simp [view,Entry.center,rotateState,translate,addPoint]
    rw [show -s.pos.1+s.pos.1=0 by omega,show -s.pos.2+s.pos.2=0 by omega]
    cases s.dir <;> rfl
  change rotateDir (eastward s.dir) s.dir=.east
  cases s.dir <;> rfl

theorem view_word (s : State) (n : Nat) :
    Entry.reads (view s) n=Entry.reads s n := by
  rw [view,Entry.reads_rotate,Entry.center,Entry.reads_translate]

theorem cell_axes {s : State} {f : Chart} (hf : f.perp) (he : s.dir=f.e) (q : Point) :
    f.u (cell s q)=f.u s.pos+(if f.positive then q.2 else -q.2) ∧
    f.v (cell s q)=f.v s.pos-q.1 := by
  obtain ⟨d,e,X,Y⟩ := f
  cases d <;> cases e <;> first
    | exact False.elim (hf rfl)
    | simp [Chart.u,Chart.v,Chart.positive,cell,he,along,Direction.left,
        eastward,rotatePoint,inverseRotation,subPoint] <;> omega

theorem first_color {s : State} {n : Nat} {w : List Bool}
    (hw : Entry.reads s n=w) {q : Point} {c : Bool}
    (hq : (Entry.initial (0,0) .east w).lookup q=some c) : s.board (cell s q)=c := by
  have hs := Entry.initial_sound (view s) n
  obtain ⟨hp,hd,hb⟩ := view_spec s
  rw [hp,hd,view_word,hw] at hs
  rw [←hb];exact hs q c hq

def patch (z c : Bool) (i v : Nat) : Option Bool :=
  (Entry.initial (0,0) .east (prefixWord z c)).lookup (-1-(v:Int),-(i:Int))

theorem ten_patch (c : Bool) :
    patch false c 1 0=some false ∧ patch false c 0 0=some true ∧
    patch false c 0 1=some true ∧ patch false c 1 1=some true := by
  cases c <;> decide +kernel

theorem usual_patch :
    patch true false 1 0=some false ∧ patch true false 0 0=some true ∧
    patch true false 0 1=some true ∧ patch true false 1 1=some false ∧
    patch true false 1 2=some false ∧ patch true false 0 2=some false := by decide +kernel

theorem rival_patch :
    patch true true 1 0=some true ∧ patch true true 2 0=some true ∧
    patch true true 3 0=some false ∧ patch true true 0 0=some false := by decide +kernel

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.cell_axes
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.first_color
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.ten_patch
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.usual_patch
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.rival_patch
