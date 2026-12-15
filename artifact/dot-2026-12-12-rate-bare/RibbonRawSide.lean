import RibbonRawPlan

/-!
# Recovering the unobserved transverse landmark

For a successful terminal output the chart at the standard landing
has its historical side front exactly five units to the left. The
portal reaches distance six for the first time after 47 more moves.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

variable {s : State} {a b c d : Int} {f : Chart} {j D X t : Nat}

theorem BasePanel.terminal (h : BasePanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    (chart s (t+360) false).positive=false ∧ Exit s (t+360) candidate := by
  have ha : Bridge s (clock (t+1) 0) true := h.bridge hs hw (by decide)
  have hd := start (show Arc s (clock (t+1) 0) true from
    ⟨ha,ha.first_depth,by rw [←ha.next_depth];exact ha.second_depth⟩)
  have hh := h.thin hs hw
  have ht := tip h hs hw
  cases he : (chart s (clock (t+1) 0) true).positive
  · exact proof.1.exits hh ht hs (k:=0) rfl rfl he hd
  exact proof.2.exits hh ht hs (k:=0) rfl rfl he hd

private theorem depth_or_east (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=D)
    (hb : Blank s f) (hg : agrees s f 6 0 X 0) (hc : candidate D X=true) :
    D=5 ∨ Hits (view s) .east 0 10 := by
  simp only [candidate,stencil,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.land_eq] at hc
  rcases hc with ((ht|⟨rfl,h⟩)|⟨rfl,h⟩)|⟨rfl,_⟩
  · exact .inl ht.1.2
  · exact .inr (east (inspect hf hs hd hu hv hb hg h pins9))
  · exact .inr (east (inspect hf hs hd hu hv hb hg h pins11))
  exact .inl rfl

private theorem side_front (h : Tip s a b c d j) (hi : InkRectangle s a b c d)
    (hp : (chart s j false).positive=false) (he : Exit s j candidate)
    (hx : record s a b c d (j+57+9)=false) :
    let q := (run s (j+57)).dir.left
    front s a b c d q (j+57)=along q (run s (j+57)).pos+5 := by
  obtain ⟨D,X,hD,hg,hc⟩ := he
  have hf := perpendicular s j false
  have hr : (chart s j false).next.positive=true := by
    rw [Chart.next_positive hf,hp];rfl
  have hd : (run s (j+57)).dir=(chart s j false).next.d := by
    simp only [chart,Chart.next,duration,Bool.false_eq_true,ite_false]
  have hu : (chart s j false).next.u (run s (j+57)).pos=1 := by
    rw [(Chart.next_uv _ _).1]
    have ht : (chart s j false).v (run s (j+57)).pos= -1 := end_v s j false
    omega
  have hv := (Chart.next_uv _ _).2.trans hD
  rcases depth_or_east (Chart.next_perp hf) hr hd hu hv (h.blank hi) hg hc with h₅|hh
  · have hdir : (run s j).dir=(run s (j+57)).dir.left := by
      rw [Chart.positive,decide_eq_true_eq,←hd] at hr;exact hr
    dsimp only
    rw [←hdir,h.side]
    simp only [chart,Chart.u] at hD;omega
  have hnorm (q : Direction) : rotateDir (eastward q) q=.east := by cases q <;> rfl
  have hu : record s a b c d (j+57+9)=true :=
    hh.physical (n:=9) (t:=j+57) (hnorm _) (by rw [h.head,Int.add_zero])
  exact False.elim (Bool.false_ne_true (hx.symm.trans hu))

theorem EndPanel.side (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    let q := (run s (t+417)).dir.left
    front s a b c d q (t+417)=along q (run s (t+417)).pos+5 := by
  obtain ⟨hp,he⟩ := h.base.terminal proof hs hw
  exact side_front (tip h.base hs hw) hs hp he h.ten

set_option maxRecDepth 4096 in
theorem fortySeven :
    let w := arcWord.take 47
    observer.fixes w=true ∧ escapes .north 5 observer w=true ∧ w.length=47 := by
  decide +kernel

theorem Paint.Portal.first_north (h : Portal s) : Hits s .north 5 47 := by
  obtain ⟨hf,he,hl⟩ := fortySeven
  rw [←hl]
  exact hits h.1 hf he

theorem EndPanel.landmark (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    record s a b c d (t+463)=true := by
  have hnorm (q : Direction) : rotateDir (eastward q) q.left=.north := by cases q <;> rfl
  have hx := (h.portal proof hs hw).first_north
  exact hx.physical (n:=46) (hnorm _) (h.side proof hs hw)

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.BasePanel.terminal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.side
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.fortySeven
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.first_north
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.landmark
