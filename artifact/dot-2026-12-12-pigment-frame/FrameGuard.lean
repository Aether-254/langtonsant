import FrameProbe

/-!
# Replacing all unreported marks by one virtual lower bound

Every earlier point must lie west of the observation window. Neither
these points nor the omitted current points can contribute to the
upper envelope. The virtual point has a lower score no larger than
any of them. It is not asserted to be a visited or black point.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette
set_option maxHeartbeats 0
variable {s t : FiniteState} {ps : List Point} {v : Point}

def gate (ps : List Point) : Int := peak ps-17
def bound (ps : List Point) : Point := (gate ps-6,18-depth ps)
def shown (ps : List Point) (v : Point) := bound ps :: v :: ps

def grade (ps : List Point) (v : Point) : Bool :=
  scan (⟨[],bound ps,.north⟩ : FiniteState).toState
    (⟨ps,v,.north⟩ : FiniteState).toState (gate ps) ps

theorem grade_iff : grade ps v=true ↔ Narrow (gate ps) (shown ps v) := by
  exact scan_exact (show (bound ps).1≤gate ps+11 from by simp [bound];omega)

def Ahead (s : FiniteState) (ps : List Point) : Prop :=
  (radius s:Int)≤gate ps-6 ∧ (radius s:Int)≤depth ps-18

theorem Ahead.old (h : Ahead s ps) (p : Point) (hp : p∈points s) :
    p.1≤gate ps-6 ∧ 18-depth ps≤p.2 := by
  have k := norm_le hp
  unfold Ahead at h
  unfold norm at k
  omega

theorem Ahead.ready (h : Ahead s ps) : radius s≤east ps ∧ radius s≤south ps := by
  unfold Ahead gate at h
  unfold east south
  omega

theorem Corner.complete (h : Corner t ps) (a : Ahead s ps)
    (p : Point) (hp : p∈snap s.toState t.toState (s.black++t.black)) :
    p∈shown ps t.pos ∨
      (p.1<gate ps ∧ lower (gate ps) (bound ps)≤lower (gate ps) p) := by
  have old (m : p∈points s) :
      p.1<gate ps ∧ lower (gate ps) (bound ps)≤lower (gate ps) p := by
    have k := a.old p m
    unfold bound lower
    simp only
    omega
  simp only [snap,FiniteState.toState,List.mem_cons,List.mem_append] at hp
  rcases hp with e|e|e|e
  · subst p
    exact Or.inr (old (by simp [points]))
  · exact Or.inl (by simp [shown,e])
  · exact Or.inr (old (List.mem_cons_of_mem _ e))
  by_cases m : p∈ps
  · exact Or.inl (by simp [shown,m])
  have k := h.hidden p e m
  right
  unfold lower bound gate
  simp only
  omega

theorem Corner.test (h : Corner t ps) (a : Ahead s ps)
    (g : grade ps t.pos=true) : Palette.test (gate ps) s t=true := by
  have pass := grade_iff.mp g
  have base := a.old s.pos (by simp [points])
  unfold Palette.test
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
  refine ⟨⟨⟨by omega,?_⟩,?_⟩,(scan_exact (show s.pos.1≤gate ps+11 by omega)).mpr ?_⟩
  · intro p hp
    have k := a.old p (List.mem_cons_of_mem _ hp)
    omega
  · obtain ⟨p,hp,e⟩ := tip_attained (proxy ps)
    change p.1=peak ps at e
    rcases List.mem_cons.mp hp with first|mem
    · rw [first] at e
      change (0:Int)=peak ps at e
      unfold Ahead gate at a
      omega
    right
    exact ⟨p,h.sub mem,by unfold gate;omega⟩
  intro l hl le r hr ge
  have rr : r∈shown ps t.pos := (h.complete a r hr).resolve_right (by intro k;omega)
  rcases h.complete a l hl with m|m
  · exact pass l m le r rr ge
  have low : (bound ps).1≤gate ps+11 := by simp [bound];omega
  have k := pass _ (by simp [shown]) low r rr ge
  omega

#print axioms grade_iff
#print axioms Corner.complete
#print axioms Corner.test
end LangtonsAnt.Pigment.Frame
