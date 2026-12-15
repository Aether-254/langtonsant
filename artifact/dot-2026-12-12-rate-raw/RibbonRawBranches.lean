import RibbonRawPaths

/-!
# The terminal trichotomy

The conclusion concerns the first A landing after the last B window.
The two non-portal alternatives force *observed* departures 9 or 34
ticks later (arrivals 10 and 35). No future B pair or A gap is used.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

def candidate (e X : Nat) :=
  stencil true e X 0 ||
    (Nat.beq e 9 && Nat.beq (Nat.land mask9 X) bits9) ||
    (Nat.beq e 11 && Nat.beq (Nat.land mask11 X) bits11) ||
    (Nat.beq e 5 && Nat.beq (Nat.land mask5 X) bits5)

variable {s : State} {a b c d : Int} {f : Chart} {j D X : Nat}

theorem outcome (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=D)
    (hb : Blank s f) (hg : agrees s f 6 0 X 0) (hc : candidate D X=true) :
    Portal (view s) ∨ Hits (view s) .east 0 10 ∨ f.v s.pos=5 ∧ Hits (view s) .north 5 35 := by
  simp only [candidate,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.land_eq] at hc
  rcases hc with ((ht|⟨rfl,h⟩)|⟨rfl,h⟩)|⟨rfl,h⟩
  · have ht : stencil f.positive D X 0=true := by rw [hs];exact ht
    have hh := observed hf hd hu hv hb hg ht
    have he : D=5 := by
      simp only [stencil,Bool.and_eq_true,Nat.beq_eq] at ht
      exact ht.1.2
    subst D
    left;refine ⟨hh,?_⟩
    intro p hp
    obtain ⟨hx,hy⟩ := front_axes hf hs hd hu hv p
    rw [(view_spec s).2.2 p]
    apply hb
    omega
  · exact .inr (.inl (east (inspect hf hs hd hu hv hb hg h pins9)))
  · exact .inr (.inl (east (inspect hf hs hd hu hv hb hg h pins11)))
  exact .inr (.inr ⟨hv,north (inspect hf hs hd hu hv hb hg h pins5)⟩)

private theorem normalized (q : Direction) :
    rotateDir (eastward q) q=.east ∧ rotateDir (eastward q) q.left=.north := by
  cases q <;> exact ⟨rfl,rfl⟩

theorem Tip.branch (h : Tip s a b c d j) (hi : InkRectangle s a b c d)
    (hp : (chart s j false).positive=false) (he : Exit s j candidate) :
    Portal (view (run s (j+57))) ∨ record s a b c d (j+57+9)=true ∨
      record s a b c d (j+57+34)=true := by
  obtain ⟨D,X,hD,hg,hc⟩ := he
  have hf := perpendicular s j false
  have hx : (chart s j false).next.positive=true := by
    rw [Chart.next_positive hf,hp];rfl
  have hd : (run s (j+57)).dir=(chart s j false).next.d := by
    simp only [chart,Chart.next,duration,Bool.false_eq_true,ite_false]
  have hu : (chart s j false).next.u (run s (j+57)).pos=1 := by
    rw [(Chart.next_uv _ _).1]
    have ht : (chart s j false).v (run s (j+57)).pos= -1 := end_v s j false
    omega
  have hv := (Chart.next_uv _ _).2.trans hD
  rcases outcome (Chart.next_perp hf) hx hd hu hv (h.blank hi) hg hc with hh|hh|⟨hl,hh⟩
  · exact .inl hh
  · right;left
    exact hh.physical (normalized _).1 (by rw [h.head,Int.add_zero])
  right;right
  have hdir : (run s j).dir=(run s (j+57)).dir.left := by
    rw [Chart.positive,decide_eq_true_eq,←hd] at hx
    exact hx
  apply hh.physical (r:=(run s j).dir)
  · rw [hdir]
    exact (normalized _).2
  rw [h.side]
  rw [(Chart.next_uv _ _).2] at hl
  simp only [chart,Chart.u] at hl
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.outcome
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.Tip.branch
