import SkiffPatch

/-!
# Actual query times and phase

Only the two prescribed initial edits are used. The unedited and
edited trajectories agree before the first new query at t+20.
-/
namespace LangtonsAnt.Pigment.Skiff
open Inlet Sluice Palette Ledger
open Buoy (place place_inj)
set_option maxHeartbeats 840000
variable {f : FiniteState} {r : Direction} {p o : Point} {t N R : Nat}

def FirstAt (f : FiniteState) (n : Nat) (p : Point) :=
  (run f.toState n).pos=p ∧ ∀ j<n, (run f.toState j).pos≠p

def Running (f : FiniteState) (t : Nat) (r : Direction) (o : Point) :=
  Echo (localState f t r o)

theorem High.positions (z : High f t r o) (e : Running f t r o) (j : Nat) :
    (run (edit f r o).toState (t+j)).pos =
      place r o (run starter.toState j).pos := by
  have h := (Fuse.route z.frame.origin z.frame.east (e j)).1
  unfold localState at h
  rw [Bight.depart r o (edit f r o).toState t j,h]

theorem High.contact (z : High f t r o) (e : Running f t r o) {k : Nat}
    (h : p∈pair) (x : (run starter.toState k).pos=p)
    (l : ∀ j<k, (run starter.toState j).pos≠p) :
    FirstAt (edit f r o) (t+k) (place r o p) := by
  refine ⟨by rw [z.positions e k,x],?_⟩
  intro j b y
  by_cases u : j<t
  · rw [(z.same.pose (Nat.le_of_lt u)).1] at y
    have v := z.record.past j u
    rw [y,Bight.shifted,high h] at v;omega
  obtain ⟨a,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt u)
  rw [z.positions e a] at y
  exact l a (by omega) (place_inj y)

theorem High.visits (z : High f t r o) (a : Probe) (e : Running f t r o) :
    FirstAt (edit f r o) (t+20) (place r o (0,2)) ∧
    FirstAt (edit f r o) (t+110) (place r o (-3,5)) :=
  ⟨z.contact e (by decide) (Lumen.placed a.2.2.2.2.1) (fun j h => (a.safe j).2.1 h),
    z.contact e (by decide) (Lumen.placed a.2.2.2.2.2.1) (fun j h => (a.safe j).2.2 h)⟩

theorem High.preserved (z : High f t r o) (a : Probe) (e : Running f t r o) :
    Match f (edit f r o) (t+20) := by
  have v := z.visits a e
  have b : Fuse.Same f.toState (edit f r o).toState (t+20) := by
    apply (Fuse.cylinder (s:=f.toState) (t:=(edit f r o).toState) rfl rfl).mpr
    intro i l
    symm
    apply decide_eq_decide.mpr
    rw [edit,List.mem_append]
    apply or_iff_left_of_imp
    intro m
    obtain ⟨p,h,k⟩ := List.mem_map.mp m
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (v.1.2 i l k.symm).elim
    exact (v.2.2 i (by omega) k.symm).elim
  exact ⟨rfl,rfl,fun i l => (b i l).symm⟩

theorem High.changed (z : High f t r o) (a : Probe) (e : Running f t r o) :
    readColor f.toState (t+20)=false ∧ readColor (edit f r o).toState (t+20)=true := by
  have v := (z.visits a e).1
  have m := z.preserved a e
  have p := ((m.pose (Nat.le_refl _)).1.symm).trans v.1
  have y : place r o (0,2)∈patch r o := inside.mpr (by decide)
  rw [readColor,readColor,p,v.1,board_unchanged_of_avoids,
    board_unchanged_of_avoids (edit f r o).toState _ _ v.2]
  · exact ⟨decide_eq_false (z.unused y),decide_eq_true (List.mem_append_right _ y)⟩
  intro i l
  rw [←(m.pose (Nat.le_of_lt l)).1]
  exact v.2 i l

theorem phase (a : Probe) (e : Running f t r o) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom (edit f r o).toState (t+255) 104 v ∧
      StandardHighwayFrom (edit f r o).toState (t+357) v := by
  apply Keel.clocked
  intro j
  have x := Keel.latched a.2.1 j
  have y := e (255+j+1) (255+j) (by omega)
  rw [localState,Bight.view,normalize_readColor] at y
  unfold readColor at x y ⊢
  rw [←run_add] at y
  rw [←run_add] at x ⊢
  rw [Nat.add_assoc]
  exact y.trans x

#print axioms High.positions
#print axioms High.contact
#print axioms High.visits
#print axioms High.preserved
#print axioms High.changed
#print axioms phase
end LangtonsAnt.Pigment.Skiff
