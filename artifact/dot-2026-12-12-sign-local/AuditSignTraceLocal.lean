import SignTraceLocal

namespace LangtonsAnt.SignTrace.Grid.Local

example (s : State) :
    ∃ L : List (Nat × Nat), L.Nodup ∧ L.length≤1300 ∧
      ∀ r d, (r,d)∈L ↔ Line s 104 r d := by
  obtain ⟨L,hl,hm,he⟩ := lines s (by decide : 4∣104) (by decide)
  exact ⟨L,hl,by omega,he⟩

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104) :
    (¬∃ U v, HighwayFrom s U 104 v) ↔
      ∃ r t, r<104 ∧ t<104 ∧ Sink s 104 r ∧ Source s 104 t ∧ Escapes s 104 r t :=
  obstruction h (by decide) hf

example {s : State} {T : Nat} {v : Point} (he : HighwayFrom s T 208 v)
    (h : Stable s 104) : Equal s s T (T+104) := inherit_period h (by decide) he

example {s : State} {r t : Nat} (h : Escapes s 104 r t) :
    r%4=t%4 := h.color (by decide) (by decide)

#print axioms at_start
#print axioms finite
#print axioms iterate
#print axioms from_full
#print axioms point
#print axioms line
#print axioms window_lines
#print axioms cofinal
#print axioms Line.clock
#print axioms Line.off
#print axioms Line.ends
#print axioms Line.plus
#print axioms apart
#print axioms offset
#print axioms Arc.irrefl
#print axioms Arc.trans
#print axioms Arc.asymm
#print axioms Arc.bounds
#print axioms Arc.color
#print axioms cancel
#print axioms later
#print axioms earlier
#print axioms branch
#print axioms confluence
#print axioms Linked.symm
#print axioms Linked.trans
#print axioms Adj.sides
#print axioms small
#print axioms delete
#print axioms reduced
#print axioms tags
#print axioms adjacency
#print axioms arcs
#print axioms lines
#print axioms width
#print axioms core
#print axioms desert
#print axioms ends
#print axioms pull
#print axioms inherit_period
#print axioms inherit_motion
#print axioms on_motion
#print axioms no_motion
#print axioms detect
#print axioms late_split
#print axioms Split.gap
#print axioms long_split
#print axioms clear_up
#print axioms Next.inside
#print axioms Next.origin
#print axioms split_test
#print axioms pigeon
#print axioms escaped
#print axioms Escapes.color
#print axioms Escapes.impossible
#print axioms obstruction

end LangtonsAnt.SignTrace.Grid.Local
