import SealSpacing

/-!
# Reading a literal silhouette from black lists

An exact view of the active region can be compared with the fixed
twenty-four entries by finite membership tests. The test consults
neither hidden ink nor the current head. A separate check for the
*initial* head and three blank lines is retained.
-/
namespace LangtonsAnt.Pigment.Seal
open Fourteen
set_option maxHeartbeats 0
variable {s : State} {b : Board} {ps qs : List Point} {f : FiniteState}

def Active (p : Point) : Prop := Lines 0 0 p ∨ SeedLive 0 (-2) p

private instance (p : Point) : Decidable (Lines 0 0 p) := by unfold Lines;infer_instance
private instance (p : Point) : Decidable (Active p) := by unfold Active SeedLive;infer_instance

theorem reports_iff :
    Reports b 0 0 ps ↔ ∀ p, Active p → (b p=true ↔ p∈ps) := by
  constructor
  · rintro ⟨l,g⟩ p (line|live)
    · exact l p line
    obtain ⟨west,bot,top,e⟩ := live
    let i := (p.1-0).toNat
    let j := (weight p- (-2)).toNat
    have vp : p=site 0 0 (i,j) := by
      apply Prod.ext <;> simp only [site,seedPoint,i,j,weight] at * <;> omega
    have y : j≤10 := by unfold j;omega
    rw [vp]
    exact g i j y e
  intro all
  refine ⟨fun p h => all _ (Or.inl h),?_⟩
  intro i j hj st
  apply all
  right
  have jh : weight (site 0 0 (i,j))- (-2)=j := by
    simp only [site,weight,seedPoint];omega
  have ih : (site 0 0 (i,j)).1-0=i := by simp [site,seedPoint]
  exact ⟨by omega,by omega,by omega,by rw [ih,jh];simpa using st⟩

def sample (ps : List Point) : Bool :=
  crown.all (fun p => decide (p∈ps)) &&
  ps.all (fun p => decide (Active p → p∈crown))

theorem sample_iff (h : Reports b 0 0 ps) :
    sample ps=true ↔ Reports b 0 0 crown := by
  rw [reports_iff] at h ⊢
  simp only [sample,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨full,only⟩ p hp
    rw [h _ hp]
    exact ⟨fun m => only p m hp,full p⟩
  intro eq
  constructor
  · intro p m
    have active : Active p := crown_sites.2.2.1 _ m
    exact (h _ active).mp ((eq _ active).mpr m)
  exact fun p m hp => (eq p hp).mp ((h p hp).mpr m)

def ready (f : FiniteState) : Bool :=
  decide (f.pos.1< -1 ∧ 0<f.pos.2) && f.black.all (fun p => decide (¬Lines 0 0 p))

theorem ready_iff : ready f=true ↔ Fresh f.toState 0 0 := by
  simp only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,b,?_⟩
    intro p l
    have m : p∉f.black := fun hp => c p hp l
    simp [FiniteState.toState,m]
  rintro ⟨a,b,c⟩
  refine ⟨⟨a,b⟩,?_⟩
  intro p m l
  have e := c p l
  simp [FiniteState.toState,m] at e

def shifted (r : Direction) (v : Point) (ps : List Point) : List Point :=
  (ps.map (rotatePoint r)).map (addPoint v)

theorem shifted_lists (r : Direction) (v : Point) (h : Lists s.board ps) :
    Lists (translate v (rotateState r s)).board (shifted r v ps) := by
  obtain ⟨g,e,m⟩ := h.as_state
  subst ps
  rw [←e,←FiniteState.toState_rotate,←FiniteState.toState_translate]
  intro p
  change decide (p∈shifted r v g.black)=true ↔ _
  rw [decide_eq_true_eq]

theorem reported (h : Lists b ps) : Reports b 0 0 ps :=
  reports_iff.mpr (fun p _ => h p)

#print axioms reports_iff
#print axioms sample_iff
#print axioms ready_iff
#print axioms shifted_lists
end LangtonsAnt.Pigment.Seal
