import RibbonReturn

/-!
# The phase-95 corner gives a standard highway after nine steps

The position and the two axes may be arbitrary. The only infinite
hypothesis is that the outward sides of the corner are white.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint

variable {s : State} {f : Chart}

theorem Portal.reads (h : Portal s) (k : Nat) :
    Entry.reads (run s (104*k)) 104=arcWord := by
  induction k generalizing s with
  | zero => exact h.word
  | succ k ih =>
    have hh := ih h.roll
    have hm (s : State) (n : Nat) (v : Point) :
        Entry.reads (run (translate v s) n) 104=Entry.reads (run s n) 104 := by
      rw [Entry.reads,Entry.reads]
      apply List.map_congr_left
      intro i _
      rw [show readColor (run (translate v s) n) i=readColor (translate v s) (n+i) by
            rw [readColor,readColor,run_add],
          translate_readColor,readColor,readColor,run_add]
    rw [hm,←run_add,show 104+104*k=104*(k+1) by omega] at hh
    exact hh

theorem Portal.all_reads (h : Portal s) (n : Nat) :
    readColor s n=standardColor (95+n) := by
  have hh := h.reads (n/104)
  have hi : n%104<104 := Nat.mod_lt _ (by decide)
  rw [Entry.reads,arcWord] at hh
  have hm := congrArg (fun l : List Bool => l[n%104]?) hh
  simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq] at hm
  rw [readColor,←run_add,show 104*(n/104)+n%104=n by omega] at hm
  rw [standardColor_eq_certifiedColor,Stencil.bits,
    show (95+n)%104=(95+n%104)%104 by omega]
  exact hm

theorem Portal.standard (h : Portal (view s)) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s 9 v := by
  apply ReadWindows.from_aligned
  intro n
  have hh := h.all_reads (9+n)
  rw [view,rotate_readColor,Entry.center,translate_readColor,
    standardColor_eq_certifiedColor,certifiedColor,
    show (95+(9+n))%104=n%104 by omega] at hh
  rw [standardColor_eq_certifiedColor]
  exact hh

theorem portal_of_dots (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) (hc : CorrectDots s) :
    Portal (view s) := by
  refine ⟨dots_suffice hf hs hd hu hv hb hc,?_⟩
  intro p hp
  obtain ⟨hx,hy⟩ := front_axes hf hs hd hu hv p
  rw [(view_spec s).2.2 p]
  apply hb
  omega

theorem portal_iff (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) :
    CorrectDots s ↔ ∀ n, readColor s n=standardColor (95+n) := by
  constructor
  · intro h n
    have hh := (portal_of_dots hf hs hd hu hv hb h).all_reads n
    rwa [view,rotate_readColor,Entry.center,translate_readColor] at hh
  intro h
  exact dots_needed (fun i _ => h i)

theorem portal_trigger (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f) (hc : CorrectDots s) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s 9 v :=
  (portal_of_dots hf hs hd hu hv hb hc).standard

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.all_reads
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Portal.standard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.portal_of_dots
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.portal_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.portal_trigger
