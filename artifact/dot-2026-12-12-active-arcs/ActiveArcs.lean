import ActiveSingleton

/-!
# The exact two-axis clock

A horizontal heading contributes −1 to the doubled x coordinate
and +1 to doubled y. Both clocks advance by one modulo four, so
returning to a point requires a multiple of four steps, independent
of the initial colors.
-/
namespace LangtonsAnt.Bilateral.Active.Arcs
open Trim Debit Focus Compact _root_.LangtonsAnt.Bilateral.Active.Singleton Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j k l m n t P : Nat}

def axis : Direction → Int
  | .north | .south => 0
  | .east | .west => 1

def X (s : State) := 2*s.pos.1-axis s.dir
def Y (s : State) := 2*s.pos.2+axis s.dir

theorem binary (d : Direction) : 0≤axis d ∧ axis d≤1 := by
  cases d <;> decide

theorem tick (s : State) :
    X (step s)%4=(X s+1)%4 ∧ Y (step s)%4=(Y s+1)%4 := by
  unfold X Y
  change (2*(move s.pos (turn (s.board s.pos) s.dir)).1-axis (turn (s.board s.pos) s.dir))%4=
      (2*s.pos.1-axis s.dir+1)%4 ∧
    (2*(move s.pos (turn (s.board s.pos) s.dir)).2+axis (turn (s.board s.pos) s.dir))%4=
      (2*s.pos.2+axis s.dir+1)%4
  cases s.board s.pos <;> cases s.dir <;>
    simp [turn,Direction.left,Direction.right,move,axis] <;> omega

theorem keys (s : State) (i : Nat) :
    X (run s i)%4=(X s+i)%4 ∧ Y (run s i)%4=(Y s+i)%4 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [run_succ,(tick _).1,(tick _).2]
    omega

theorem revisit (h : (run s i).pos=(run s j).pos) : i%4=j%4 := by
  have hi := keys s i
  have hj := keys s j
  have h₀ := binary (run s i).dir
  have h₁ := binary (run s j).dir
  unfold X Y at hi hj
  rw [h] at hi
  omega

theorem annual (h : HighwayFrom s 0 P v) :
    (P : Int)%4=(2*v.1)%4 ∧ (P : Int)%4=(2*v.2)%4 ∧ P%2=0 := by
  have hh := h 0 (Nat.zero_le _)
  rw [Nat.zero_add,run_zero] at hh
  have hk := keys s P
  simp only [X,Y,hh.1,hh.2] at hk
  omega

def size (v : Point) := max v.1.natAbs v.2.natAbs

theorem charge (hi : i≤j) (he : i%2=j%2)
    (h : (run s j).pos=addPoint (run s i).pos v) : 2*size v≤j-i := by
  have hh := positions (run s i) (j-i)
  rw [← run_add,Nat.add_sub_of_le hi,h] at hh
  simp only [Near,addPoint,size] at hh ⊢
  omega

theorem back (hi : j≤i) (he : i%2=j%2)
    (h : (run s j).pos=addPoint (run s i).pos v) : 2*size v≤i-j := by
  have hh := positions (run s j) (i-j)
  rw [← run_add,Nat.add_sub_of_le hi,h] at hh
  simp only [Near,addPoint,size] at hh ⊢
  omega

theorem twice (v : Point) : size (addPoint v v)=2*size v := by
  simp only [size,addPoint]
  omega

end LangtonsAnt.Bilateral.Active.Arcs

/-!
# Exact adjacent visit pair around the period boundary

The singleton is first encountered at t inside a block. Its shifted
copy has its last departure j inside that block. The very next visit
to this latter site is t+P, not merely some visit on the next tail.
-/
namespace LangtonsAnt.Bilateral.Active.Arcs
open Trim Debit Focus Compact _root_.LangtonsAnt.Bilateral.Active.Singleton Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j k l m n t P : Nat}

def Consecutive (s : State) (i j : Nat) :=
  i<j ∧ (run s i).pos=(run s j).pos ∧
    ∀ n, i<n → n<j → (run s n).pos≠(run s j).pos

theorem Consecutive.cost (h : Consecutive s i j) : (j-i)%4=0 ∧ i+4≤j := by
  have hp := revisit h.2.1
  have hl := h.1
  omega

theorem adjacent (h : HighwayFrom (singleBlack p) 0 P v) (hc : Screen p P v t)
    (hj : Carries (singleBlack p) P j) :
    Consecutive (singleBlack p) j (t+P) := by
  obtain ⟨hl,hq⟩ := (carries_iff h hc.stock j).mp hj
  have hb := hl.1
  refine ⟨by omega,hq.trans hc.next.symm,?_⟩
  intro i hi ht he
  by_cases hm : i<P
  · exact hl.2 i hi hm (he.trans (hc.next.trans hq.symm))
  · let n := i-P
    have hn : i=n+P := by unfold n;omega
    rw [hn,(h n (Nat.zero_le _)).1,hc.next] at he
    have hh : (run (singleBlack p) n).pos=p := by
      apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at he ⊢ <;> omega
    exact hc.cut.other (visit_iff.mpr ⟨n,by omega,hh.trans hc.site.symm⟩)

theorem aligned (h : HighwayFrom (singleBlack p) 0 P v) (hc : Screen p P v t)
    (hj : Carries (singleBlack p) P j) : j%2=t%2 ∧ j≠t := by
  obtain ⟨_,he,_⟩ := adjacent h hc hj
  have ha := annual h
  have hg := revisit he
  refine ⟨by omega,?_⟩
  intro ht
  rw [ht,hc.site,hc.next] at he
  apply hc.drift
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  apply Prod.ext <;> simp only [addPoint] at hx hy ⊢ <;> omega

end LangtonsAnt.Bilateral.Active.Arcs

/-!
# Two orders, with no rounding slack
-/
namespace LangtonsAnt.Bilateral.Active.Arcs
open Trim Debit Focus Compact _root_.LangtonsAnt.Bilateral.Active.Singleton Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j k l m n t P : Nat}

theorem right (h : HighwayFrom (singleBlack p) 0 P v) (hc : Screen p P v t)
    (hj : Carries (singleBlack p) P j) (ht : t<j) :
    2*size v≤j-t ∧ j-t+4≤P := by
  have he := (aligned h hc hj).1
  have hq := ((carries_iff h hc.stock j).mp hj).2
  have hl := (adjacent h hc hj).cost.2
  have hf : (run (singleBlack p) j).pos=addPoint (run (singleBlack p) t).pos v :=
    hq.trans (by rw [hc.site])
  exact ⟨charge (Nat.le_of_lt ht) he.symm hf,by omega⟩

theorem left (h : HighwayFrom (singleBlack p) 0 P v) (hc : Screen p P v t)
    (hj : Carries (singleBlack p) P j) (ht : j<t) :
    2*size v≤t-j ∧ 4*size v≤j+P-t ∧ 6*size v≤P := by
  have he := (aligned h hc hj).1
  have ha := annual h
  have hl := hc.inside
  have hq := ((carries_iff h hc.stock j).mp hj).2
  have hg : (run (singleBlack p) (j+P)).pos =
      addPoint (run (singleBlack p) t).pos (addPoint v v) := by
    rw [(h j (Nat.zero_le _)).1,hq,hc.site]
    exact addPoint_assoc p v v
  have hx := charge (by omega : t≤j+P) (by omega) hg
  rw [twice] at hx
  have hf : (run (singleBlack p) j).pos=addPoint (run (singleBlack p) t).pos v :=
    hq.trans (by rw [hc.site])
  have hy := back (Nat.le_of_lt ht) he.symm hf
  omega

theorem witness (hp : 0<P) (h : HighwayFrom (singleBlack p) 0 P v) :
    ∃ t j, Screen p P v t ∧ Carries (singleBlack p) P j ∧
      (run (singleBlack p) j).pos=addPoint p v ∧ Consecutive (singleBlack p) j (t+P) ∧
      (t+P-j)%4=0 ∧ j%2=t%2 ∧
      ((t<j ∧ 2*size v≤j-t ∧ j-t+4≤P) ∨
       (j<t ∧ 2*size v≤t-j ∧ 4*size v≤j+P-t ∧ 6*size v≤P)) := by
  obtain ⟨t,hc,_⟩ := literal hp h
  obtain ⟨j,hj,hq,_⟩ := hc.carry
  have hn := adjacent h hc hj
  obtain ⟨he,hl⟩ := aligned h hc hj
  refine ⟨t,j,hc,hj,hq,hn,hn.cost.1,he,?_⟩
  by_cases ht : t<j
  · exact Or.inl ⟨ht,right h hc hj ht⟩
  · exact Or.inr ⟨by omega,left h hc hj (by omega)⟩

end LangtonsAnt.Bilateral.Active.Arcs
