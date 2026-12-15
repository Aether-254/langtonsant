import EightFlight

/-!
# The geometric obligations of an eight-layer window

All reasoning here is parametric in one finite list of footprint
inequalities. Initial ink may be wholly unrelated to the strip.
-/
namespace LangtonsAnt.Pigment.Eight
open Seal Palette BoardTrace
set_option maxHeartbeats 0
variable {s : State} {i k : Nat} {R : Int}

def Footprint : Prop :=
  ∀ i : Fin 104, let p := (puppet i.val).1
    0≤p.1 ∧ p.1≤7 ∧ -3≤p.2 ∧ p.2≤3

theorem box (f : Footprint) (h : Track s) (hi : i<104) :
    s.pos.1≤(run s i).pos.1 ∧ (run s i).pos.1≤s.pos.1+7 ∧
    s.pos.2-3≤(run s i).pos.2 ∧ (run s i).pos.2≤s.pos.2+3 := by
  have b := f ⟨i,hi⟩
  rw [(h.follows i).1]
  simp only [addPoint] at b ⊢
  omega

theorem crossed (s : State) : middle (step s)=addPoint s.pos (step s).pos := by
  cases d : turn (s.board s.pos) s.dir <;> simp only [step,d,middle,move,addPoint] <;>
    apply Prod.ext <;> simp only <;> omega

theorem edge (f : Footprint) (h : Track s) (hi : i<104) :
    2*s.pos.1-1≤(middle (run s i)).1 ∧
      (0<i → 2*s.pos.1≤(middle (run s i)).1) ∧
      (middle (run s i)).2≤2*s.pos.2+6 := by
  cases i with
  | zero => simp only [run_zero,middle,h.heading,move];omega
  | succ i =>
    have a := box f h (i:=i) (by omega)
    have b := box f h hi
    rw [run_succ,crossed]
    rw [run_succ] at b
    simp only [addPoint]
    omega

theorem closes (h : Track s) (hi : i<104) (g : R<s.pos.1) : Arrives R (run s i) 103 := by
  by_cases e : i=0
  · subst i
    exact ⟨0,by omega,h,fun j le => by rw [show j=0 by omega];exact g⟩
  refine ⟨104-i,by omega,?_,?_⟩
  · rw [←run_add,show i+(104-i)=104 by omega]
    exact h.next.1
  intro j _
  rw [←run_add]
  exact Int.lt_of_lt_of_le g (Fourteen.seed_stays h.heading h.matches _).1

def x (s : State) (k : Nat) := s.pos.1 + 2*(k:Int)
def y (s : State) (k : Nat) := s.pos.2 - 2*(k:Int)

structure Span (k : Nat) (X Y : Int) (t : State) : Prop where
  far : 3*(k:Int)+40≤2*X ∧ 3*(k:Int)+40≤ -2*Y
  right : 2*X-1≤(middle t).1
  down : (middle t).2≤2*Y+6
  soon : ∀ R<X, Arrives R t 103
  ink : ∀ p, t.board p=true → norm p≤3*k ∧ p.1≤X+7 ∧ Y-3≤p.2 ∧
    2*(p.1-7)≤(middle t).1

theorem in_box (h : Track s) (f : Footprint) (hi : i<104)
    (j : Nat) (hj : j<104*k+i) :
    s.pos.1≤(run s j).pos.1 ∧ (run s j).pos.1≤x s k+7 ∧
    y s k-3≤(run s j).pos.2 ∧ (run s j).pos.2≤s.pos.2+3 ∧
    (i=0 → (run s j).pos.1≤x s k+5) := by
  obtain ⟨track,pos⟩ := h.blocks (j/104)
  have a := box f track (i:=j%104) (by omega)
  rw [←run_add,show 104*(j/104)+j%104=j by omega,pos] at a
  unfold x y
  omega

private theorem size {p : Point} (a : -3*(k:Int)≤p.1) (b : p.1≤3*(k:Int))
    (c : -3*(k:Int)≤p.2) (d : p.2≤3*(k:Int)) : norm p≤3*k := by unfold norm;omega

theorem corridor (f : Footprint) (h : Track s) (hf : FiniteSupport s.board) :
    ∃ K : Nat, ∀ k≥K, ∀ i<104, Span k (x s k) (y s k) (run s (104*k+i)) := by
  obtain ⟨g,rfl⟩ := finite_form hf
  have loc : norm g.toState.pos≤radius g := norm_le (s:=g) (p:=g.pos) (by simp [points])
  have loc' : -(radius g:Int)≤g.toState.pos.1 ∧ g.toState.pos.1≤radius g ∧
      -(radius g:Int)≤g.toState.pos.2 ∧ g.toState.pos.2≤radius g := by
    unfold norm at loc;omega
  refine ⟨4*radius g+50,?_⟩
  intro k lk i hi
  obtain ⟨track,pos⟩ := h.blocks k
  have e := edge f track hi
  rw [←run_add,pos] at e
  change 2*x g.toState k-1≤_ ∧ (0<i → 2*x g.toState k≤_) ∧ _≤2*y g.toState k+6 at e
  refine ⟨by unfold x y;omega,e.1,e.2.2,?_,?_⟩
  · intro R l
    rw [run_add]
    exact closes track hi (by rw [pos];exact l)
  intro p black
  by_cases been : ∃ j<104*k+i, (run g.toState j).pos=p
  · obtain ⟨j,jl,rfl⟩ := been
    have t := in_box h f hi j jl
    refine ⟨size (by omega) (by unfold x at t;omega) (by unfold y at t;omega) (by omega),
      t.2.1,t.2.2.1,?_⟩
    by_cases z : i=0
    · have b := t.2.2.2.2 z
      omega
    have b := e.2.1 (by omega)
    omega
  have eq := TraceHull.untouched g.toState (104*k+i) p (fun j jh u => been ⟨j,jh,u⟩)
  rw [eq] at black
  have m : p∈g.black := by simpa [FiniteState.toState] using black
  have old : norm p≤radius g := norm_le (s:=g) (List.mem_cons_of_mem _ m)
  have b : p.1≤radius g ∧ -(radius g:Int)≤p.2 := by unfold norm at old;omega
  unfold x y at e ⊢
  omega

#print axioms box
#print axioms edge
#print axioms closes
#print axioms in_box
#print axioms corridor
end LangtonsAnt.Pigment.Eight
