import LedgerBuild

/-!
# A least realization in the north-facing frame

The recovered list is duplicate-free, has the original tape, and is
entirely visited during that tape. Its length is the minimum among
all realizations regardless of starting pose.
-/
namespace LangtonsAnt.Pigment.Ledger
open Fuse
set_option maxHeartbeats 0
variable {f g : FiniteState} {n : Nat}

def model (w : List Bool) : FiniteState := ⟨collect (0,0) .north w,(0,0),.north⟩

def frame (f : FiniteState) : Prop := f.pos=(0,0) ∧ f.dir=.north

theorem place (f : FiniteState) :
    ∃ g : FiniteState, frame g ∧ g.black.length=f.black.length ∧ EqualReads g.toState f.toState := by
  obtain ⟨r,v,x,d⟩ := align f.toState blank
  let g := (f.rotate r).translate v
  have e : g.toState=translate v (rotateState r f.toState) := by
    rw [←FiniteState.toState_rotate,←FiniteState.toState_translate]
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · exact (congrArg State.pos e).trans x
  · exact (congrArg State.dir e).trans d
  · simp only [g,FiniteState.translate,FiniteState.rotate,List.length_map]
  intro k
  rw [e,translate_readColor,rotate_readColor]

theorem distinct (xs : List Bool) : (model xs).black.Nodup :=
  collect_distinct _ _ _

theorem on_frame (h : frame g) (n : Nat) (p : Point) :
    p∈(model (tape g.toState n)).black ↔ Seen g n p ∧ p∈g.black := by
  change p∈collect (0,0) .north (tape g.toState n) ↔ _
  rw [←h.1,←h.2]
  have a := collected (s:=g.toState) (p:=p) (n:=n)
  exact a.trans (and_congr_right fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)

theorem framed (h : frame g) (n : Nat) :
    let m := model (tape g.toState n)
    Same m.toState g.toState n ∧ m.black.length≤g.black.length ∧ Covered m n := by
  let m := model (tape g.toState n)
  have a (p : Point) : p∈m.black ↔ Seen g n p ∧ p∈g.black := on_frame h n p
  have x : m.toState.pos=g.toState.pos := h.1.symm
  have d : m.toState.dir=g.toState.dir := h.2.symm
  have w : Same m.toState g.toState n := by
    apply (cylinder x d).mpr
    intro k l
    exact decide_eq_decide.mpr ((a _).trans (and_iff_right ⟨k,l,rfl⟩))
  refine ⟨w,(distinct _).length_le_of_subset (fun {p} t => ((a p).mp t).2),?_⟩
  intro p t
  obtain ⟨k,l,e⟩ := ((a p).mp t).1
  exact ⟨k,l,(route x d (shorten w (Nat.le_of_lt l))).1.trans e⟩

theorem least (f : FiniteState) (n : Nat) :
    let m := model (tape f.toState n)
    Same m.toState f.toState n ∧ m.black.length≤f.black.length ∧ Covered m n := by
  obtain ⟨g,h,d,e⟩ := place f
  have tape' : tape g.toState n=tape f.toState n :=
    tape_eq.mpr (fun k _ => e k)
  have b := framed h n
  rw [tape',d] at b
  exact ⟨fun k l => (b.1 k l).trans (e k),b.2⟩

#print axioms place
#print axioms framed
#print axioms least
end LangtonsAnt.Pigment.Ledger
