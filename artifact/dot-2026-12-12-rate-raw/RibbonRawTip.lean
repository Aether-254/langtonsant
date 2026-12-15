import RibbonRawPanel

/-!
# The last B chart without a successor on its own axis

The only two front conditions mention times at or before the first
A arrival (j+57). In particular no upper bound on the terminal
distance to the B edge is imposed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {a b c d : Int} {q : Direction} {i j t : Nat}

theorem front_mono (s : State) (a b c d : Int) (q : Direction) (h : i≤j) :
    front s a b c d q i ≤ front s a b c d q j := edge_mono _ _ h

theorem front_ink (hs : InkRectangle s a b c d) (q : Direction) {p : Point}
    (h : (run s t).board p=true) : along q p ≤ front s a b c d q t := by
  induction t with
  | zero =>
    have ha := hs p h
    cases q <;> simp only [front,along,edge] <;> omega
  | succ t ih =>
    apply Int.le_trans _ (front_mono _ _ _ _ _ _ (Nat.le_succ _))
    by_cases he : p=(run s t).pos
    · rw [he];exact front_head _ _ _ _ _ _ _
    apply ih
    change flip _ _ _=true at h
    rw [flip_other _ he] at h
    exact h

structure Tip (s : State) (a b c d : Int) (j : Nat) : Prop where
  gate : Opening s j false
  entry : front s a b c d (run s (j+57)).dir (j+56) <
    along (run s (j+57)).dir (run s (j+57)).pos
  side : front s a b c d (run s j).dir (j+57) =
    along (run s j).dir (run s j).pos + 1

private theorem same (v : Bool) (n : Nat) (h : (if n%2=0 then v else !v)=v) : n%2=0 := by
  split at h
  next he => exact he
  cases v <;> contradiction

private theorem before_flip {u : State} {p : Point} (hp : p≠u.pos)
    (h : (step u).board p=true) : u.board p=true := by
  change flip _ _ _=true at h
  rw [flip_other _ hp] at h
  exact h

theorem tip (h : BasePanel s a b c d t) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : Tip s a b c d (t+360) := by
  have hu : Opening s (t+360) false := h.opening hs hw (k:=7) (by decide)
  refine ⟨hu,?_,?_⟩
  · have hm : record s a b c d (t+416)=true := (h 416 (by decide)).mpr (by unfold beat;decide)
    obtain ⟨q,hq⟩ := mark.mp hm
    change front s a b c d (run s (t+416+1)).dir (t+416) < _
    rw [grows hq]
    exact hq
  have hn : (run s (t+370)).dir=(run s (t+360)).dir := hu.first.facing
  have hb : record s a b c d (t+369)=true := (h 369 (by decide)).mpr (by unfold beat;decide)
  have he := marked hb
  rw [show t+369+1=t+370 by rfl,hn] at he
  have hx : front s a b c d (run s (t+360)).dir (t+370+47) =
      front s a b c d (run s (t+360)).dir (t+370) := by
    apply stays
    intro i hi hd
    have ha := congrArg Direction.horizontal hd
    change arrivalX s (t+370+i)=arrivalX s (t+359) at ha
    rw [show t+370+i=t+359+(i+11) by omega,arrival_shift] at ha
    have hj := same (arrivalX s (t+359)) (i+11) ha
    rw [Nat.add_assoc,Bool.eq_false_iff,Ne,h (370+i) (by rw [panelBase,decide_eq_true_eq];omega)]
    unfold beat;omega
  rw [he] at hx
  exact hx.trans hu.first.next

theorem Tip.before (h : Tip s a b c d j) (hi : i<57) :
    0≤(chart s j false).v (run s (j+i)).pos := by
  have ha := Int.le_trans (front_head s a b c d (run s (j+57)).dir (j+i))
    (front_mono _ _ _ _ _ _ (show j+i≤j+56 by omega))
  have hh := h.entry
  simp only [chart,Chart.v,duration,Bool.false_eq_true,ite_false]
  omega

theorem Tip.ceiling (h : Tip s a b c d j) (hi : i≤57) :
    0≤(chart s j false).u (run s (j+i)).pos := by
  have ha := Int.le_trans (front_head s a b c d (run s j).dir (j+i))
    (front_mono _ _ _ _ _ _ (show j+i≤j+57 by omega))
  rw [h.side] at ha
  simp only [chart,Chart.u];omega

theorem Tip.blank (h : Tip s a b c d j) (hs : InkRectangle s a b c d) :
    Blank (run s (j+57)) (chart s j false).next := by
  intro p hp
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨hu,hv⟩ := Chart.next_uv (chart s j false) p
  rw [hu,hv] at hp
  simp only [chart,Chart.u,Chart.v,duration,Bool.false_eq_true,ite_false] at hp
  rcases hp with hx|hy
  · have hf := h.entry
    have ha := front_head s a b c d (run s (j+57)).dir (j+56)
    have he : p≠(run s (j+56)).pos := by intro he;rw [he] at hx;omega
    rw [show j+57=j+56+1 by rfl,run_succ] at hh
    have := front_ink hs (run s (j+57)).dir (before_flip he hh)
    omega
  have := front_ink hs (run s j).dir hh
  rw [h.side] at this
  omega

theorem Tip.head (h : Tip s a b c d j) :
    front s a b c d (run s (j+57)).dir (j+57) =
      along (run s (j+57)).dir (run s (j+57)).pos := by
  rw [show j+57=j+56+1 by rfl,front_step]
  exact Int.max_eq_right (Int.le_of_lt h.entry)

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.front_mono
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.front_ink
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.tip
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.before
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.ceiling
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.blank
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.head
