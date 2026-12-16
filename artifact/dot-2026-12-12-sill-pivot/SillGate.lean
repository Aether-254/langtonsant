import SillRay
import BightTrigger

/-!
# A pivot on an already used boundary

At the pivot we are about to read black. The open forward side
was white before the transit. The pivot and selected sites of
its boundary may have been used. `Clear` asks only that those
noncentral sites actually queried by KITE are clean at launch.
-/
namespace LangtonsAnt.Pigment.Sill
open Palette Ledger Bight
open Buoy (place)
set_option maxHeartbeats 810000
variable {f g : FiniteState} {r : Direction} {o p : Point} {T i k : Nat}

structure Hinge (f : FiniteState) (T : Nat) (r : Direction) (o : Point) : Prop where
  origin : (view r o f.toState T).pos=(0,0)
  facing : (view r o f.toState T).dir=.east
  past : ∀ i<T, Bight.level r (run f.toState i).pos≤Bight.level r o
  pivot : (view r o f.toState T).board (0,0)=true

def Clear (f : FiniteState) (T : Nat) (r : Direction) (o : Point) :=
  ∀ x, Need x → (view r o f.toState T).board (On x)=false

def Echo (g : FiniteState) (T : Nat) (r : Direction) (o : Point) :=
  ∀ k, Fuse.Same (view r o g.toState T) Kite.starter.toState k

theorem Hinge.same (z : Hinge f T r o) : Match f (Bight.add f r o) T := by
  refine ⟨rfl,rfl,?_⟩
  apply (Fuse.cylinder (s:=(Bight.add f r o).toState) (t:=f.toState) rfl rfl).mpr
  intro i l
  apply decide_eq_decide.mpr
  rw [Bight.add,List.mem_append]
  exact or_iff_left_of_imp fun h => (Int.not_lt_of_ge (z.past i l) (beyond h)).elim

theorem Hinge.copied (z : Hinge f T r o) :
    (view r o (Bight.add f r o).toState T).pos=(0,0) ∧
    (view r o (Bight.add f r o).toState T).dir=.east := by
  obtain ⟨x,d⟩ := z.same.pose (Nat.le_refl _)
  have h := And.intro z.origin z.facing
  simp only [view,normalize,rotateState,translate,x,d] at h ⊢
  exact h

theorem Hinge.front (z : Hinge f T r o) (b : 2*(radius f:Int)<Bight.level r o)
    (a : 0<weight p) :
    (view r o (Bight.add f r o).toState T).board p=Kite.starter.toState.board p := by
  have u : Bight.level r o<Bight.level r (place r o p) := by rw [shifted];omega
  have h : ∀ i<T, (run (Bight.add f r o).toState i).pos≠place r o p := by
    intro i l q
    rw [(z.same.pose (Nat.le_of_lt l)).1] at q
    have w := z.past i l
    rw [q] at w;omega
  rw [view_bit,board_unchanged_of_avoids _ _ _ h]
  change _=decide (p∈(0,0)::pair)
  apply decide_eq_decide.mpr
  have d : p≠(0,0) := by intro e;rw [e] at a;contradiction
  rw [Bight.add,List.mem_append,Bight.here,List.mem_cons]
  simp [d,absent b (Int.le_of_lt u)]

theorem Hinge.line (z : Hinge f T r o) (x : Int) :
    (view r o (Bight.add f r o).toState T).board (On x)=
    (view r o f.toState T).board (On x) := by
  rw [view_bit,view_bit,(Fuse.route (s:=(Bight.add f r o).toState) (t:=f.toState)
    rfl rfl z.same.reads).2.2]
  apply decide_eq_decide.mpr
  rw [Bight.add,List.mem_append]
  apply or_iff_left_of_imp
  intro h
  have v := beyond h
  rw [shifted,rim] at v;omega

theorem white {x : Int} (a : Need x) : Kite.starter.toState.board (On x)=false := by
  apply decide_eq_false
  simp only [Kite.starter,List.mem_cons,List.not_mem_nil,or_false,On,Prod.mk.injEq]
  unfold Need at a;omega

theorem Hinge.exact (z : Hinge f T r o) (b : 2*(radius f:Int)<Bight.level r o)
    (h : Probe) : Echo (Bight.add f r o) T r o ↔ Clear f T r o := by
  have q (k : Nat) := Fuse.cylinder (n:=k) (s:=view r o (Bight.add f r o).toState T)
    (t:=Kite.starter.toState) z.copied.1 z.copied.2
  constructor
  · intro e x a
    obtain ⟨k,v⟩ := (footprint h x).mpr (.inr a)
    have y := (q (k+1)).mp (e (k+1)) k (by omega)
    rw [v,z.line,white a] at y
    exact y
  intro c k
  apply (q k).mpr
  intro i _
  have u := Kite.protected_run Kite.checked.1 Kite.checked.2.1 i
  by_cases w : weight (run Kite.starter.toState i).pos=0
  · have v := Sill.line w
    have a := (footprint h _).mp ⟨i,v⟩
    rw [v,z.line]
    rcases a with a|a
    · rw [a]
      exact z.pivot
    rw [c _ a,white a]
  exact z.front b (by omega)

#print axioms Hinge.same
#print axioms Hinge.copied
#print axioms Hinge.front
#print axioms Hinge.line
#print axioms white
#print axioms Hinge.exact
end LangtonsAnt.Pigment.Sill
