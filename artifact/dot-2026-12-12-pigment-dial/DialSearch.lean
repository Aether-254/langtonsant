import DialProbe

/-!
# Exact finite search from the black list alone at the observed time

Try four rotations and the translations taking a supplied black cell
to a distinguished required dot. The mask is shared within each phase.
No time, pose or direction at the observation is an input.
-/
namespace LangtonsAnt.Pigment.Dial
set_option maxHeartbeats 0
variable {f : FiniteState} {ps : List Point} {i : Fin 104} {n : Nat}
    {r : Direction} {v : Point}

abbrev Label := Fin 104 × Direction × Point

def proposals (ps : List Point) (i : Fin 104) : List (Direction × Point) :=
  let q := pivot i
  [Direction.north,.east,.south,.west].flatMap fun r =>
    ps.map fun p => (r,subPoint q (rotatePoint r p))

theorem proposed (l : Lists (run f.toState n).board ps) (h : Witness f.toState n i r v) :
    (r,v)∈proposals ps i := by
  have req := anchor i
  have b := (h.2 _ (mem_stencil.mp req).2).mpr req
  rw [translate_run,rotate_run] at b
  have m := (Seal.shifted_lists r v l _).mp b
  obtain ⟨p,k,e⟩ := List.mem_map.mp m
  obtain ⟨q,kq,rfl⟩ := List.mem_map.mp k
  apply List.mem_flatMap.mpr
  refine ⟨r,by cases r <;> simp,List.mem_map.mpr ⟨q,kq,?_⟩⟩
  have a := congrArg Prod.fst e
  have d := congrArg Prod.snd e
  simp only [addPoint] at a d
  exact Prod.ext rfl (by apply Prod.ext <;> simp only [subPoint] <;> omega)

def sweep (f : FiniteState) (ps : List Point) (i : Fin 104) : List (Direction × Point) :=
  let mask := stencil i
  (proposals ps i).filter fun e =>
    ready i ((f.rotate e.1).translate e.2) && compareChart i mask (Seal.shifted e.1 e.2 ps)

theorem sweep_iff (l : Lists (run f.toState n).board ps) :
    (r,v)∈sweep f ps i ↔ Witness f.toState n i r v := by
  unfold sweep
  rw [List.mem_filter]
  change (r,v)∈proposals ps i ∧ trial f ps i r v=true ↔ _
  rw [trial_iff l]
  exact and_iff_right_of_imp (proposed l)

def placements (f : FiniteState) (ps : List Point) : List Label :=
  (List.finRange 104).flatMap fun i => (sweep f ps i).map (Prod.mk i)

theorem placements_iff (l : Lists (run f.toState n).board ps) :
    (i,r,v)∈placements f ps ↔ Witness f.toState n i r v := by
  rw [placements,List.mem_flatMap,←sweep_iff l]
  constructor
  · rintro ⟨k,_,m⟩
    obtain ⟨p,d,e⟩ := List.mem_map.mp m
    cases e
    exact d
  exact fun h => ⟨i,by simp,List.mem_map.mpr ⟨(r,v),h,rfl⟩⟩

theorem single (l : Lists (run f.toState n).board ps)
    {a b : Label} (x : a∈placements f ps) (y : b∈placements f ps) : a=b := by
  obtain ⟨i,r,v⟩ := a
  obtain ⟨j,r',w⟩ := b
  obtain ⟨d,h,k⟩ := unique ((placements_iff l).mp y) ((placements_iff l).mp x)
  rw [d,h,k]

def decode (f : FiniteState) (ps : List Point) : Option Label := (placements f ps).head?

theorem decode_iff (l : Lists (run f.toState n).board ps) :
    decode f ps=some (i,r,v) ↔ Witness f.toState n i r v := by
  unfold decode
  rw [←placements_iff l]
  cases e : placements f ps with
  | nil => simp
  | cons a rest =>
    simp only [List.head?_cons,Option.some.injEq]
    constructor
    · rintro rfl
      exact List.mem_cons_self
    intro m
    exact single l (by rw [e];exact List.mem_cons_self) (by rw [e];exact m)

def recognize (f : FiniteState) (ps : List Point) : Bool := (decode f ps).isSome

theorem recognize_iff (l : Lists (run f.toState n).board ps) :
    recognize f ps=true ↔ Found f.toState n := by
  unfold recognize
  constructor
  · intro h
    cases e : decode f ps with
    | none => simp [e] at h
    | some a =>
      obtain ⟨i,r,v⟩ := a
      exact ⟨i,r,v,(decode_iff l).mp e⟩
  rintro ⟨i,r,v,h⟩
  rw [(decode_iff l).mpr h]
  rfl

theorem identified (f : FiniteState) :
    EventuallyStandard f.toState ↔ ∃ n, recognize f (f.run n).black=true := by
  rw [criterion f.finiteSupport]
  apply exists_congr
  intro n
  apply Iff.symm
  apply recognize_iff
  intro p
  rw [←f.toState_run]
  simp [FiniteState.toState]

theorem stable (f : FiniteState) :
    ∃ T, ∀ n≥T, ∀ ps, Lists (run f.toState n).board ps →
      (recognize f ps=true ↔ EventuallyStandard f.toState) := by
  obtain ⟨T,h⟩ := settles f.finiteSupport
  exact ⟨T,fun n m _ l => (recognize_iff l).trans (h n m)⟩

#print axioms sweep_iff
#print axioms placements_iff
#print axioms single
#print axioms decode_iff
#print axioms recognize_iff
#print axioms identified
#print axioms stable
end LangtonsAnt.Pigment.Dial
