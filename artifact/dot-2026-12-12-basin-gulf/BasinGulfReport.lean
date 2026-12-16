import BasinGulfSplit

/-!
# Three remaining conditions

In the bounded case either **one fixed sign** suffices. The
unbounded case retains the sinking condition for **both** signs.
These conditions are not discharged by a numerical table here.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid

def NoLedge (w : Nat) (q : Bool) : Prop :=
  ∀ {s : State} {L : Int}, FiniteSupport s.board → Cap s w → Gone s q →
    Band s q → Floor s q L → Ledge s w q L → False

def NoSink (w : Nat) (q : Bool) : Prop :=
  ∀ {s : State}, FiniteSupport s.board → Cap s w → Gone s q →
    Abyss s q → Sinks s w q → False

variable {s : State} {w : Nat} {q t : Bool} {L H : Int}

theorem NoLedge.reject (none : NoLedge w t) (hf : FiniteSupport s.board)
    (h : Cap s w) (g : Gone s q) (p : Paired s w q L H) : False := by
  by_cases hq : t=q
  · subst t;exact none hf h g p.bounded p.lower p.direct
  have he : t=(!q) := by cases t <;> cases q <;> simp_all
  subst t
  exact none (finiteSupport_rotate hf _) (h.rotate _) g.turn p.bounded.turn p.upper p.transverse

theorem NoLedge.bounded (none : NoLedge w t) (hf : FiniteSupport s.board)
    (h : Cap s w) (hw : w≤11) (g : Gone s q) (b : Band s q) : EventuallyStandard s := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,p⟩ := pair h hw hf g hn b
  exact none.reject hf h g p

theorem classifies_iff (lo : 10≤w) (hi : w≤11) (t : Bool) :
    Classifies w ↔ NoLedge w t ∧ NoSink w false ∧ NoSink w true := by
  constructor
  · intro hc
    have reject {s : State} {q : Bool} {R : Int → Int → Prop}
        (hf : FiniteSupport s.board) (h : Cap s w) (a : Samples s w q R) : False :=
      a.records.nonstandard ((hc hf).mp ⟨0,h⟩)
    exact ⟨fun hf h _ _ _ d => reject hf h d,
      fun hf h _ _ d => reject hf h d,fun hf h _ _ d => reject hf h d⟩
  rintro ⟨fixed,neg,pos⟩ s hf
  refine ⟨?_,fun hs => standard_tail hs lo⟩
  intro ht
  apply Classical.byContradiction
  intro hn
  obtain ⟨T,h,r,q,g,hout⟩ := (tail_iff_witness hi hf).mp ⟨ht,hn⟩
  have hr := finiteSupport_rotate (finiteSupport_run _ hf T) r
  have hr' := h.rotate r
  rcases hout with ⟨a,d⟩|⟨_,_,p⟩
  · cases q
    · exact neg hr hr' g a d
    exact pos hr hr' g a d
  exact fixed.reject hr hr' g p

theorem no_ledge_of_rebound {d : Nat} (b : Rebound w d q) : NoLedge w q :=
  fun hf h _ _ _ a => b.no_records hf h (Samples.records a)

theorem no_sink_of_rebound {d : Nat} (b : Rebound w d q) : NoSink w q :=
  fun hf h _ _ a => b.no_records hf h (Samples.records a)

end LangtonsAnt.Basin.Gulf
