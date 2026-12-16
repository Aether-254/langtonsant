import GraphLetter

/-!
# One functional edge: two intervals of progress with one interval of lookahead
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

/-- One partial successor on compressed eastern letters.
The self-address check also rejects extraneous names outside the range.
The third interval starts *at* the returned eastern arrival. -/
def arc (m : Nat) (a : Letter) : Option Letter :=
  let s := (sample m a).s
  if address m s 0 0=a ∧ scan m 3 false s 0 0=true then some (label m s 0 0 1)
  else none

variable {m n i : Nat} {s : State} {X Y : Int} {a b : Letter}

theorem arc_iff : arc m a=some b ↔
    address m (sample m a).s 0 0=a ∧ Trail m false (sample m a).s 0 0 3 ∧
    label m (sample m a).s 0 0 1=b := by
  rw [←scan_iff (sample_start _ _) (sample_walls _ _)]
  unfold arc
  dsimp only
  split
  · next h => exact ⟨fun e => ⟨h.1,h.2,Option.some.inj e⟩,fun h => congrArg some h.2.2⟩
  next h => exact ⟨by intro e;contradiction,fun e => (h ⟨e.1,e.2.1⟩).elim⟩

/-- Exact for **any** actual state already certified to execute its
first interval. The old state is not replaced by the generated image. -/
theorem arc_actual (h : Interval m false s X Y) (hm : 0<m) :
    arc m (address m s X Y)=some b ↔
      Trail m false s X Y 3 ∧ label m s X Y 1=b := by
  rw [arc_iff,image_iff h hm]
  constructor
  · rintro ⟨_,p,he⟩
    exact ⟨p,(label_same hm p (i:=1) (by decide)).symm.trans he⟩
  rintro ⟨p,he⟩
  exact ⟨normalized h hm,p,(label_same hm p (i:=1) (by decide)).trans he⟩

theorem label_bound (hm : 0<m) (p : Trail m false s X Y n) (hi : 2*i<n) :
    Bounded m (label m s X Y i) :=
  (code_address (first (shift p (i:=i) (by omega)) (by omega)) hm).1

theorem endpoints (hm : 0<m) (h : arc m a=some b) : Bounded m a ∧ Bounded m b := by
  obtain ⟨ha,p,hb⟩ := arc_iff.mp h
  exact ⟨ha ▸ (code_address (first p (by decide)) hm).1,
    hb ▸ label_bound hm p (by decide : 2*1<3)⟩

def walk (m : Nat) : Nat → Letter → Option Letter
  | 0,a => some a
  | n+1,a => (arc m a).bind (walk m n)

theorem initial (h : walk m (n+1) a=some b) :
    address m (sample m a).s 0 0=a ∧ Interval m false (sample m a).s 0 0 := by
  rw [walk,Option.bind_eq_some_iff] at h
  obtain ⟨_,he,_⟩ := h
  obtain ⟨ha,p,_⟩ := arc_iff.mp he
  exact ⟨ha,first p (by decide)⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.arc_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.arc_actual
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.label_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.endpoints
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.initial
