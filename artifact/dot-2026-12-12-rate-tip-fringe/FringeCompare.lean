import FringeCrop

/-!
# Same-read coupling, including arbitrary changes on never-read cells
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {m n j d : Nat} {s t : State} {X Y : Int}

theorem unchanged_queries (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (h : ∀ i<n, s.board (run t i).pos=t.board (run t i).pos) :
    (run s n).pos=(run t n).pos ∧
    (run s n).dir=(run t n).dir ∧
    ∀ p, s.board p=t.board p → (run s n).board p=(run t n).board p := by
  induction n with
  | zero => exact ⟨hp,hd,fun _ h => h⟩
  | succ n ih =>
    obtain ⟨hx,hy,ha⟩ := ih (fun i hi => h i (by omega))
    have hh := ha _ (h n (Nat.lt_succ_self _))
    refine ⟨?_,?_,?_⟩
    · simp only [run_succ,step,hx,hy,hh]
    · simp only [run_succ,step,hx,hy,hh]
    intro p h
    simp only [run_succ,step,flip,hx,ha p h]

/-- Only the *strict* interior board is identified. No claim of
full board equality on the hardwired diagonal, even when j=0. -/
structure Mirror (m : Nat) (s z : State) (X Y : Int) : Prop where
  pos : z.pos=(s.pos.1-X,s.pos.2-Y)
  dir : z.dir=s.dir
  ink : ∀ p : Point, p.2-p.1<↑m → z.board p=s.board (X+p.1,Y+p.2)

def image (m d : Nat) (s : State) (X Y : Int) :=
  (seed m d (expand m (code m s X Y))).s

theorem mirror (p : Trail m false s X Y n) (hn : 0<n) (hd : s.pos=(X,Y+↑d))
    (hj : j≤delay m*n) :
    Mirror m (run s j) (run (image m d s X Y) j) X Y := by
  let a := image m d s X Y
  have h := first p hn
  have hp : (translate (X,Y) a).pos=s.pos := by
    rw [hd];simp only [translate,addPoint,a,image,seed,Int.add_zero]
  have hh : (translate (X,Y) a).dir=s.dir := h.heading.symm
  have e := unchanged_queries (n:=j) hp hh (by
    intro i hi
    exact exact_query p (Nat.lt_of_lt_of_le hi hj))
  rw [translate_run] at e
  obtain ⟨he,hr,hi⟩ := e
  constructor
  · simp only [translate,addPoint] at he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp only at hx hy
    change (run a j).pos=_
    exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)
  · exact hr
  intro z hz
  have hb := hi (addPoint (X,Y) z) (by
    simp only [translate,subPoint_addPoint]
    exact exact_inside h z hz)
  simp only [translate,subPoint_addPoint] at hb
  exact hb

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.unchanged_queries
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.mirror
