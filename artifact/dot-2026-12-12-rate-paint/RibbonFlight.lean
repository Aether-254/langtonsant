import RibbonLane

/-!
# Geometry shared by the ordinary step and hidden jumps

We keep the actual remaining time n in the proof only.  The checker
may use any upper bound r. The last step has heading e, so there are
floor(n/2) horizontal and ceil(n/2) vertical moves remaining.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def face (f : Chart) (d : Direction) : Nat :=
  if d=f.d then 0 else if d=f.e then 3 else if d=Entry.opposite f.d then 2 else 1

theorem face_turn {f : Chart} (h : f.perp) (d : Direction) (c : Bool) :
    face f (turn c d)=rotate f.positive c (face f d) := by
  obtain ⟨a,b,X,Y⟩ := f
  cases a <;> cases b <;> first
    | exact False.elim (h rfl)
    | cases d <;> cases c <;>
      simp [face,turn,Direction.left,Direction.right,Chart.positive,Entry.opposite] <;> decide

theorem move_axes {f : Chart} (h : f.perp) (d : Direction) (p : Point) :
    let q := move p d
    let a := face f d
    (a=0 ∧ f.u q=f.u p-1 ∧ f.v q=f.v p) ∨
    (a=2 ∧ f.u q=f.u p+1 ∧ f.v q=f.v p) ∨
    (a=1 ∧ f.u q=f.u p ∧ f.v q=f.v p+1) ∨
    (a=3 ∧ f.u q=f.u p ∧ f.v q=f.v p-1) := by
  obtain ⟨a,b,X,Y⟩ := f
  cases a <;> cases b <;> first
    | exact False.elim (h rfl)
    | cases d <;> simp [face,Chart.u,Chart.v,along,Entry.opposite,move] <;> omega

structure Flight (s : State) (f : Chart) (b : Batch) (n : Nat) : Prop where
  perp : f.perp
  plus : f.positive=b.pos
  wide : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0
  box : ∀ j<n, 0≤f.u (run s j).pos ∧ f.u (run s j).pos<32 ∧
    0≤f.v (run s j).pos ∧ f.v (run s j).pos<32
  last : (run s n).dir=f.e ∧ f.v (run s n).pos= -1 ∧
    InRange (!b.a) (f.u (run s n).pos)

variable {s : State} {f : Chart} {b : Batch} {j n k : Nat}

theorem Flight.drop (h : Flight s f b n) (hj : j+k=n) :
    Flight (run s j) f b k := by
  refine ⟨h.perp,h.plus,h.wide,?_,?_⟩
  · intro a ha;rw [←run_add];exact h.box _ (by omega)
  rw [←run_add,hj];exact h.last

theorem Flight.tail (h : Flight s f b (n+1)) : Flight (step s) f b n :=
  h.drop (j:=1) (by omega)

theorem Flight.reach (h : Flight s f b n) (hj : j+k=n) :
    Reach (f.u s.pos) (f.u (run s j).pos) (n/2-k/2) ∧
    Reach (f.v s.pos) (f.v (run s j).pos) ((n+1)/2-(k+1)/2) := by
  have hp : f.e.horizontal≠f.d.horizontal := h.perp
  have hf := axis s n
  rw [h.last.1] at hf
  obtain ⟨hd,he⟩ :
      stride f.d s.dir j=n/2-k/2 ∧ stride f.e s.dir j=(n+1)/2-(k+1)/2 := by
    simp only [stride]
    cases hd : f.d.horizontal <;> cases he : f.e.horizontal <;>
      cases hs : s.dir.horizontal <;> simp [hd,he,hs] at hp hf ⊢ <;>
      first | contradiction | omega
  have hu := travel f.d s j
  have hv := travel f.e s j
  rw [hd] at hu;rw [he] at hv
  simp only [Chart.u,Chart.v,Reach] at *
  omega

theorem Flight.even_axis (h : Flight s f b n) (q : Nat) (hq : face f s.dir=q) :
    n%2=(q+1)%2 := by
  have ha := axis s n
  rw [h.last.1] at ha
  have hp := h.perp
  obtain ⟨a,c,X,Y⟩ := f
  cases a <;> cases c <;> first
    | exact False.elim (hp rfl)
    | cases hd : s.dir <;> rw [hd] at ha hq <;>
      simp [face,Direction.horizontal,Entry.opposite] at ha hq <;>
      first | contradiction | omega

theorem Flight.budget (h : Flight s f b n) :
    f.v s.pos+1≤(↑((n+1)/2):Int) ∧
    (f.u s.pos+f.v s.pos+(n:Int))%2=if b.a then 1 else 0 := by
  obtain ⟨hu,hv⟩ := h.reach (j:=n) (k:=0) rfl
  obtain ⟨_,hy,_,_,he⟩ := h.last
  unfold Reach at hu hv
  rw [hy] at hv
  have hs : (↑(n/2):Int)+(↑((n+1)/2):Int)=n := by omega
  simp only [show 0/2=0 from rfl,Nat.sub_zero] at hu hv
  have heq : f.u s.pos+f.v s.pos+(n:Int) =
      (f.u (run s n).pos - 1) -
        ((f.u (run s n).pos - f.u s.pos - (↑(n/2):Int)) +
         (-1 - f.v s.pos - (↑((n+1)/2):Int))) := by omega
  refine ⟨by omega,?_⟩
  rw [heq,Int.sub_emod,Int.add_emod,hu.2.2,hv.2.2]
  rw [Int.sub_emod (f.u (run s n).pos) 1,he]
  cases b.a <;> decide

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.face_turn
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.move_axes
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.reach
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.even_axis
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.budget
