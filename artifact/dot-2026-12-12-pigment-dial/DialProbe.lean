import DialClock
import DialList
import SealReadout

/-!
# Headless testing at a specified phase and placement

The first test consults the initial position and initial stripes,
the second only colors on the phase-dependent observed set. In
particular exact reports can omit any ink outside that set.
-/
namespace LangtonsAnt.Pigment.Dial
set_option maxHeartbeats 0
variable {b : Board} {ps : List Point} {f : FiniteState}
    {i : Fin 104} {n : Nat} {r : Direction} {v : Point}

def Report (i : Fin 104) (b : Board) (ps : List Point) : Prop :=
  ∀ p, Active i p → (b p=true ↔ p∈ps)

def compareChart (i : Fin 104) (mask ps : List Point) : Bool :=
  mask.all (fun p => decide (p∈ps)) && ps.all (fun p => decide (Active i p → p∈mask))

theorem sample_iff (l : Report i b ps) :
    compareChart i (stencil i) ps=true ↔ Seen i b := by
  simp only [compareChart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨full,only⟩ p a
    rw [l _ a]
    exact ⟨fun m => only p m a,full p⟩
  intro eq
  constructor
  · intro p m
    have a := (mem_stencil.mp m).2
    exact (l _ a).mp ((eq _ a).mpr m)
  exact fun p m hp => (eq p hp).mp ((l p hp).mpr m)

private instance (i : Fin 104) (p : Point) : Decidable (Stripes i p) := by
  unfold Stripes pair
  infer_instance

def ready (i : Fin 104) (f : FiniteState) : Bool :=
  decide (f.pos.1< -1 ∧ 4<f.pos.2) && f.black.all (fun p => decide (¬Stripes i p))

theorem ready_iff : ready i f=true ↔ Fresh i f.toState := by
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

def probe (f : FiniteState) (ps : List Point) (i : Fin 104) : Bool :=
  ready i f && compareChart i (stencil i) ps

theorem probe_iff (l : Report i (run f.toState n).board ps) :
    probe f ps i=true ↔ Fresh i f.toState ∧ Seen i (run f.toState n).board := by
  rw [probe,Bool.and_eq_true,ready_iff,sample_iff l]

theorem probe_sound (l : Report i (run f.toState n).board ps) (yes : probe f ps i=true) :
    EventuallyStandard f.toState := by
  obtain ⟨a,b⟩ := (probe_iff l).mp yes
  exact future a b

def trial (f : FiniteState) (ps : List Point) (i : Fin 104) (r : Direction) (v : Point) : Bool :=
  probe ((f.rotate r).translate v) (Seal.shifted r v ps) i

theorem trial_iff (l : Lists (run f.toState n).board ps) :
    trial f ps i r v=true ↔ Witness f.toState n i r v := by
  have a : Report i (run ((f.rotate r).translate v).toState n).board (Seal.shifted r v ps) := by
    rw [FiniteState.toState_translate,FiniteState.toState_rotate,translate_run,rotate_run]
    exact fun p _ => Seal.shifted_lists r v l p
  rw [trial,probe_iff a,FiniteState.toState_translate,FiniteState.toState_rotate]
  rfl

#print axioms sample_iff
#print axioms ready_iff
#print axioms probe_iff
#print axioms probe_sound
#print axioms trial_iff
end LangtonsAnt.Pigment.Dial
