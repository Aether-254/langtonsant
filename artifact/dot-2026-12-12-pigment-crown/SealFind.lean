import SealReadout

/-!
# Headless finite search with an exact specification

Every placement covers the distinguished dot (0,−1), so the
translations need only be tried at current black cells. An exact
list of all current black sites and the initial finite state are
enough; the ant's current head and the time are not inputs.
-/
namespace LangtonsAnt.Pigment.Seal
set_option maxHeartbeats 0
variable {f : FiniteState} {ps : List Point} {r : Direction} {v : Point} {n : Nat}

def trial (f : FiniteState) (ps : List Point) (r : Direction) (v : Point) : Bool :=
  ready ((f.rotate r).translate v) && sample (shifted r v ps)

theorem trial_iff (l : Lists (run f.toState n).board ps) :
    trial f ps r v=true ↔ Mounted crown f.toState n r v := by
  rw [trial,Bool.and_eq_true,ready_iff,FiniteState.toState_translate,
    FiniteState.toState_rotate,sample_iff (reported (shifted_lists r v l))]
  unfold Mounted
  dsimp only
  rw [translate_run,rotate_run]

def proposals (ps : List Point) : List (Direction × Point) :=
  [Direction.north,.east,.south,.west].flatMap fun r =>
    ps.map fun p => (r,subPoint (0,-1) (rotatePoint r p))

theorem proposed (l : Lists (run f.toState n).board ps)
    (h : Mounted crown f.toState n r v) : (r,v)∈proposals ps := by
  have req : (0,-1)∈crown := List.mem_cons_self
  have b := (reports_iff.mp h.2 (0,-1) (crown_sites.2.2.1 _ req)).mpr req
  rw [translate_run,rotate_run] at b
  have m := (shifted_lists r v l _).mp b
  obtain ⟨p,k,e⟩ := List.mem_map.mp m
  obtain ⟨q,kq,rfl⟩ := List.mem_map.mp k
  apply List.mem_flatMap.mpr
  refine ⟨r,by cases r <;> simp,List.mem_map.mpr ⟨q,kq,?_⟩⟩
  have a := congrArg Prod.fst e
  have d := congrArg Prod.snd e
  simp only [addPoint] at a d
  exact Prod.ext rfl (by apply Prod.ext <;> simp only [subPoint] <;> omega)

def placements (f : FiniteState) (ps : List Point) : List (Direction × Point) :=
  (proposals ps).filter fun e => trial f ps e.1 e.2

theorem placements_iff (l : Lists (run f.toState n).board ps) :
    (r,v)∈placements f ps ↔ Mounted crown f.toState n r v := by
  rw [placements,List.mem_filter]
  exact ⟨fun k => (trial_iff l).mp k.2,fun h => ⟨proposed l h,(trial_iff l).mpr h⟩⟩

theorem single (l : Lists (run f.toState n).board ps)
    {a b : Direction × Point} (x : a∈placements f ps) (y : b∈placements f ps) :
    a=b := by
  obtain ⟨r,v⟩ := a
  obtain ⟨r',w⟩ := b
  obtain ⟨h,k⟩ := crown_unique ((placements_iff l).mp y) ((placements_iff l).mp x)
  rw [h,k]

def recognize (f : FiniteState) (ps : List Point) : Bool :=
  !(placements f ps).isEmpty

theorem recognize_iff (l : Lists (run f.toState n).board ps) :
    recognize f ps=true ↔ Placed crown f.toState n := by
  unfold recognize
  constructor
  · intro h
    cases e : placements f ps with
    | nil => simp [e] at h
    | cons p rest =>
      obtain ⟨r,v⟩ := p
      exact ⟨r,v,(placements_iff l).mp (by rw [e];exact List.mem_cons_self)⟩
  rintro ⟨r,v,h⟩
  have m := (placements_iff l).mpr h
  cases e : placements f ps with
  | nil => rw [e] at m;contradiction
  | cons p rest => rfl

theorem recognized (l : Lists (run f.toState n).board ps)
    (yes : recognize f ps=true) : EventuallyStandard f.toState :=
  crown_chart.sound ((recognize_iff l).mp yes)

theorem identified (f : FiniteState) :
    EventuallyStandard f.toState ↔ ∃ n, recognize f (f.run n).black=true := by
  rw [crown_iff f.finiteSupport]
  apply exists_congr
  intro n
  apply Iff.symm
  apply recognize_iff
  intro p
  rw [←f.toState_run]
  simp [FiniteState.toState]

theorem flashes (f : FiniteState) :
    ∃ T, ∀ n≥T, ∀ ps, Lists (run f.toState n).board ps →
      (recognize f ps=true ↔ EventuallyStandard f.toState ∧ n%104=T%104) := by
  by_cases u : EventuallyStandard f.toState
  · obtain ⟨r,T,v,h⟩ := crown_regular f.finiteSupport u
    refine ⟨T,?_⟩
    intro n j ps l
    rw [recognize_iff l]
    constructor
    · intro a
      have e := crown_chart.slot a ⟨r,_,h 0⟩
      exact ⟨u,by simpa using e⟩
    rintro ⟨_,e⟩
    rw [show n=T+104*((n-T)/104) by omega]
    exact ⟨r,_,h _⟩
  refine ⟨0,?_⟩
  intro n _ ps l
  exact ⟨fun yes => (u (recognized l yes)).elim,fun a => (u a.1).elim⟩

#print axioms trial_iff
#print axioms placements_iff
#print axioms single
#print axioms recognize_iff
#print axioms recognized
#print axioms identified
#print axioms flashes
end LangtonsAnt.Pigment.Seal
