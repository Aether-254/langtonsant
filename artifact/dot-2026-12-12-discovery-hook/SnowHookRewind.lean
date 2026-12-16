import SnowHookStart

/-!
# One-step rewind of a right-right-right-left hook

The fourth queried cell is initially black and lies immediately
behind the starting head. Remove just that mark and start there:
the new first update restores the old state exactly. The resulting
path repeats a single queried cell at time 4.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
open Survey

variable {s : Trace} {i : Nat}

def prior (s : Trace) : FiniteState :=
  ⟨s.seed.black.erase (site s 3),site s 3,turn true s.seed.dir⟩

theorem Starts.rear (h : Starts s) : move (site s 3) s.seed.dir=s.seed.pos := by
  rw [nextSite s 2,nextSite s 1,nextSite s 0,nextDir s 2,nextDir s 1,nextDir s 0,
    h.first,h.second,h.third,show dir s 0=s.seed.dir from rfl,show site s 0=s.seed.pos from rfl]
  cases s.seed.dir <;> apply Prod.ext <;> simp [turn,Direction.right,move] <;> omega

theorem Starts.ink (h : Starts s) : site s 3∈s.seed.black := by
  have := h.length
  have he := h.fourth
  unfold bit at he
  rw [(s.fresh 3 (by omega)).ink] at he
  exact of_decide_eq_true he

theorem Starts.count (h : Starts s) : (prior s).black.Nodup ∧
    (prior s).black.length+1=s.cost := by
  have he := List.length_erase_of_mem h.ink
  have hl : 0<s.seed.black.length := List.length_pos_of_mem h.ink
  refine ⟨List.Nodup.erase _ s.clean,?_⟩
  change (s.seed.black.erase (site s 3)).length+1=s.seed.black.length
  omega

theorem Starts.reenter (h : Starts s) : step (prior s).toState=s.seed.toState := by
  have ha : (prior s).toState.board (site s 3)=false := by
    exact decide_eq_false (s.clean.not_mem_erase (a:=site s 3))
  have hb : flip (prior s).toState.board (site s 3)=s.seed.toState.board := by
    funext p
    by_cases he : p=site s 3
    · subst p
      rw [flip_same,ha]
      exact (show s.seed.toState.board (site s 3)=true from decide_eq_true h.ink).symm
    · simp [flip,he,prior,FiniteState.toState,s.clean.mem_erase_iff]
  have hd : turn false (turn true s.seed.dir)=s.seed.dir := by cases s.seed.dir <;> rfl
  simp only [step,show (prior s).toState.pos=site s 3 from rfl,
    show (prior s).toState.dir=turn true s.seed.dir from rfl,ha,hb,hd,h.rear] <;> rfl

theorem Starts.shift (h : Starts s) (i : Nat) :
    run (prior s).toState (i+1)=run s.seed.toState i := by
  rw [Nat.add_comm,run_add]
  change run (step (prior s).toState) i=_
  rw [h.reenter]

theorem Starts.sites (h : Starts s) (p : Point) :
    Seen (prior s).toState (s.n+1) p ↔ Seen s.seed.toState s.n p := by
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact ⟨3,h.length,he⟩
    | succ j =>
      rw [h.shift] at he
      exact ⟨j,by omega,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i+1,by omega,by rw [h.shift,he]⟩

theorem Starts.volume (h : Starts s) : reach (prior s).toState (s.n+1)=s.n := by
  have hs (p : Point) : p∈arrivals (prior s).toState (fun _ => true) (s.n+1) ↔
      p∈arrivals s.seed.toState (fun _ => true) s.n := by
    rw [arrivals_iff,arrivals_iff,h.sites]
  have he : reach (prior s).toState (s.n+1)=reach s.seed.toState s.n :=
    Nat.le_antisymm
      ((Survey.unique _ _ _).length_le_of_subset (fun p hp => (hs p).mp hp))
      ((Survey.unique _ _ _).length_le_of_subset (fun p hp => (hs p).mpr hp))
  exact he.trans s.counts.1

theorem Starts.duplicate (h : Starts s) :
    (run (prior s).toState 4).pos=(prior s).pos ∧
    readColor (prior s).toState 0=false ∧ readColor (prior s).toState 4=true := by
  have ha : (prior s).toState.board (site s 3)=false :=
    decide_eq_false (s.clean.not_mem_erase (a:=site s 3))
  unfold readColor
  rw [h.shift 3]
  exact ⟨rfl,ha,h.fourth⟩

#print axioms Starts.rear
#print axioms Starts.count
#print axioms Starts.reenter
#print axioms Starts.volume
#print axioms Starts.duplicate
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
