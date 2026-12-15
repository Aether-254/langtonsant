import RibbonStencil

/-!
# Exact 23-cell test at a phase-95 corner

There are 13 black and 10 white requirements in the small rectangle.
The forward implication below assumes the two stated half-planes
are white. No finiteness condition on the board is used.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def dots : Entry.Memory := pins.filter fun q => decide (q.1.2≤5)

def CorrectDots (s : State) : Prop :=
  ∀ (p : Point) (c : Bool), (p,c)∈dots → s.board (cell s p)=c

set_option maxRecDepth 8192 in
theorem dots_checked :
    dots.length=23 ∧ (dots.map Prod.fst).Nodup ∧ (dots.filter Prod.snd).length=13 ∧
    dots.all (fun q => decide (-4≤q.1.1 ∧ q.1.1≤ -1 ∧ -1≤q.1.2 ∧ q.1.2≤5))=true ∧
    dots.all (fun q => (Entry.initial (0,0) .east arcWord).lookup q.1 == some q.2)=true := by
  decide +kernel

variable {s : State} {f : Chart}

theorem dots_needed (hr : ∀ i<104, readColor s i=standardColor (95+i)) :
    CorrectDots s := by
  have hw : Entry.reads s 104=arcWord := by
    rw [Entry.reads,arcWord]
    apply List.map_congr_left
    intro i hi
    rw [hr i (List.mem_range.mp hi),standardColor_eq_certifiedColor,Stencil.bits]
  intro p c hp
  have he := List.all_eq_true.mp dots_checked.2.2.2.2 (p,c) hp
  exact first_color hw (beq_iff_eq.mp he)

theorem dots_suffice (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) (hc : CorrectDots s) :
    observer.Holds (view s) := by
  obtain ⟨hp,he,hw⟩ := view_spec s
  refine ⟨hp.symm,he.symm,?_⟩
  intro p
  change (view s).board p ∈ Entry.options pins p
  rw [hw,Entry.options]
  obtain ⟨hx,hy⟩ := front_axes hf hs hd hu hv p
  cases hz : pins.lookup p with
  | none =>
    by_cases ha : 0≤p.1
    · simp [ha,hb _ (.inl (by omega) : f.u (cell s p)≤1 ∨ f.v (cell s p)<0)]
    cases h' : s.board (cell s p) <;> simp [ha]
  | some c =>
    obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp hz
    have hm : (p,c)∈pins := by rw [hl];simp
    change s.board (cell s p)∈[c]
    rw [List.mem_singleton]
    by_cases ha : p.2≤5
    · exact hc _ _ (List.mem_filter.mpr ⟨hm,decide_eq_true ha⟩)
    have ht := List.all_eq_true.mp pin_values (p,c) hm
    simp only [datum,decide_eq_true_eq] at ht
    rw [hb _ (.inr (by omega) : f.u (cell s p)≤1 ∨ f.v (cell s p)<0)]
    rcases ht with ⟨_,h⟩|h
    · exact h.symm
    omega

theorem dots_iff (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) :
    CorrectDots s ↔ ∀ i<104, readColor s i=standardColor (95+i) := by
  refine ⟨fun hc => ?_,dots_needed⟩
  have hh := (dots_suffice hf hs hd hu hv hb hc).fixed turns
  rw [view_word,Entry.reads,arcWord,List.length_map,List.length_range] at hh
  intro i hi
  have hm := congrArg (fun l : List Bool => l[i]?) hh
  rw [standardColor_eq_certifiedColor,Stencil.bits]
  simpa only [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq] using hm

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.dots_checked
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.dots_needed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.dots_suffice
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.dots_iff
