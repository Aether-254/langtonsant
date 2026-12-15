import RibbonExact

/-!
# Renewal of the 23-cell corner test

The fixed 104 steps end at (2,2) facing east. No step paints the
next two blank half-planes. At every one of the 23 shifted sites,
either a known last visit or the original white boundary supplies
the required color. The rest of the board need not be finite.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint

def landed := observer.walk arcWord

set_option maxRecDepth 8192 in
theorem returns :
    landed.p=(2,2) ∧ landed.d=.east ∧
    landed.u.all (fun z => decide (z.1.1<2 ∧ z.1.2≤7))=true ∧
    dots.all (fun q => Entry.options landed.u (q.1.1+2,q.1.2+2) == [q.2])=true := by
  decide +kernel

variable {s : State} {p : Point} {t : Entry.Trace}

private theorem past {l : List Bool} (h : (t.walk l).u.lookup p=none) :
    t.u.lookup p=none := by
  induction l generalizing t with
  | nil => exact h
  | cons c l ih =>
    have hh := ih (t:=t.next c) h
    change ((t.p,!c)::t.u).lookup p=none at hh
    rw [List.lookup_cons] at hh
    cases h' : p==t.p <;> rw [h'] at hh
    · exact hh
    contradiction

theorem never_touched (ht : t.Holds s) {n : Nat}
    (hp : (t.walk (Entry.reads s n)).u.lookup p=none) :
    (run s n).board p=s.board p := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [Entry.reads_cons] at hp
    rw [Nat.add_comm n 1,run_add]
    have h := ih ht.next hp
    refine h.trans ?_
    have hn := past (t:=t.next (s.board s.pos)) (l:=Entry.reads (step s) n) hp
    have he : p≠s.pos := by
      intro hh
      simp [Entry.Trace.next,ht.1,hh] at hn
    change flip s.board s.pos p=s.board p
    rw [flip,ite_eq_right he]

def Clear (s : State) : Prop := ∀ p : Point, 0≤p.1 ∨ 5<p.2 → s.board p=false

def Portal (s : State) : Prop := observer.Holds s ∧ Clear s

theorem Portal.word (h : Portal s) : Entry.reads s 104=arcWord := by
  have hh := h.1.fixed turns
  rwa [show arcWord.length=104 by rw [arcWord,List.length_map,List.length_range]] at hh

theorem Portal.finish (h : Portal s) : landed.Holds (run s 104) := by
  have hh := h.1.walk 104
  rw [h.word] at hh
  exact hh

private theorem shift_board (s : State) (p : Point) :
    (translate (-2,-2) s).board p=s.board (p.1+2,p.2+2) := by
  change s.board (p.1- -2,p.2- -2)=_
  rw [show p.1- -2=p.1+2 by omega,show p.2- -2=p.2+2 by omega]

theorem Portal.clear_next (h : Portal s) :
    Clear (translate (-2,-2) (run s 104)) := by
  intro q hq
  let p : Point := (q.1+2,q.2+2)
  rw [shift_board,never_touched h.1]
  · exact h.2 p (by dsimp [p];omega)
  rw [h.word]
  change landed.u.lookup p=none
  cases he : landed.u.lookup p with
  | none => rfl
  | some c =>
    obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp he
    have hm : (p,c)∈landed.u := by rw [hl];simp
    have hb := List.all_eq_true.mp returns.2.2.1 (p,c) hm
    simp only [p,decide_eq_true_eq] at hb
    omega

private theorem fresh (hh : landed.Holds s) (hb : Clear (translate (-2,-2) s)) :
    Portal (translate (-2,-2) s) := by
  refine ⟨⟨?_,?_,?_⟩,hb⟩
  · change (0,0)=addPoint (-2,-2) s.pos
    rw [←hh.1,returns.1]
    rfl
  · change Direction.east=s.dir
    rw [←hh.2.1,returns.2.1]
  intro p
  change _ ∈ Entry.options pins p
  rw [Entry.options]
  cases hz : pins.lookup p with
  | none =>
    by_cases ha : 0≤p.1
    · rw [hb p (.inl ha)];simp only [ite_eq_left ha,List.mem_singleton]
    cases h' : (translate (-2,-2) s).board p <;> simp only [ite_eq_right ha,List.mem_cons,List.not_mem_nil] <;> simp
  | some c =>
    obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp hz
    have hm : (p,c)∈pins := by rw [hl];simp
    change (translate (-2,-2) s).board p∈[c]
    by_cases ha : p.2≤5
    · have hd : (p,c)∈dots := List.mem_filter.mpr ⟨hm,decide_eq_true ha⟩
      have hv := beq_iff_eq.mp (List.all_eq_true.mp returns.2.2.2 (p,c) hd)
      have hu := hh.2.2 (p.1+2,p.2+2)
      change Entry.options landed.u (p.1+2,p.2+2)=[c] at hv
      rw [hv] at hu
      rw [shift_board]
      exact hu
    have ht := List.all_eq_true.mp pin_values (p,c) hm
    simp only [datum,decide_eq_true_eq] at ht
    rw [List.mem_singleton,hb p (.inr (by omega))]
    rcases ht with ⟨_,h'⟩|h'
    · exact h'.symm
    omega

theorem Portal.roll (h : Portal s) : Portal (translate (-2,-2) (run s 104)) :=
  fresh h.finish h.clear_next

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.returns
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.never_touched
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.word
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.finish
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.clear_next
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.roll
