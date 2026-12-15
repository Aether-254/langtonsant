import RibbonMotion

/-!
# Sharp phase-95 trigger length under the corner guard

Eighty-seven consecutive prescribed reads are enough and cannot
be reduced to eighty-six. The negative example concerns matching
this read phase from the current time, not eventual standardness.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint

private def head87 := arcWord.take 87

private theorem required :
    dots.all (fun q => (Entry.initial (0,0) .east head87).lookup q.1 == some q.2)=true := by
  decide +kernel

variable {s : State} {f : Chart}

theorem enough87 (hr : ∀ i<87, readColor s i=standardColor (95+i)) : CorrectDots s := by
  have hw : Entry.reads s 87=head87 := by
    rw [Entry.reads,head87,arcWord,←List.map_take,List.take_range,
      show min 87 104=87 by decide]
    apply List.map_congr_left
    intro i hi
    rw [hr i (List.mem_range.mp hi),standardColor_eq_certifiedColor,Stencil.bits]
  intro p c hp
  have he := List.all_eq_true.mp required (p,c) hp
  exact first_color hw (beq_iff_eq.mp he)

theorem reads87 (hf : f.perp) (hs : f.positive=true) (hd : s.dir=f.d)
    (hu : f.u s.pos=1) (hv : f.v s.pos=5) (hb : Blank s f)
    (hr : ∀ i<87, readColor s i=standardColor (95+i)) :
    ∀ n, readColor s n=standardColor (95+n) :=
  (portal_iff hf hs hd hu hv hb).mp (enough87 hr)

def ShortGuard (n : Nat) : Prop :=
  ∀ (s : State) (f : Chart), FiniteSupport s.board → f.perp → f.positive=true → s.dir=f.d →
    f.u s.pos=1 → f.v s.pos=5 → Blank s f →
    (∀ i<n, readColor s i=standardColor (95+i)) →
    ∀ i, readColor s i=standardColor (95+i)

namespace Missing

def swap : Entry.Trace := ⟨(0,0),.east,((-3,1),true)::pins⟩

def state : State := ⟨fun p => (swap.u.lookup p).getD false,(0,0),.east⟩

def axes : Chart := ⟨.east,.north,1,5⟩

set_option maxRecDepth 8192 in
private theorem audit :
    swap.fixes ((arcWord.take 86)++[true])=true ∧
    swap.u.all (fun q => decide (q.2=true → q.1.1<0 ∧ q.1.2≤5))=true ∧
    (arcWord[86]?)=some false := by decide +kernel

private theorem ink {p : Point} (h : state.board p=true) :
    (p,true)∈swap.u := by
  change (swap.u.lookup p).getD false=true at h
  cases he : swap.u.lookup p with
  | none => rw [he] at h;contradiction
  | some c =>
    rw [he] at h
    change c=true at h
    subst c
    obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp he
    rw [hl];simp

theorem finite : FiniteSupport state.board :=
  ⟨swap.u.map Prod.fst,fun _ h => List.mem_map.mpr ⟨_,ink h,rfl⟩⟩

theorem clear : Blank state axes := by
  intro p hp
  change 1-p.1≤1 ∨ 5-p.2<0 at hp
  cases he : state.board p with
  | false => rfl
  | true =>
    have hb := List.all_eq_true.mp audit.2.1 (p,true) (ink he)
    simp only [decide_eq_true_eq,true_implies] at hb
    omega

private theorem held : swap.Holds state := by
  refine ⟨rfl,rfl,?_⟩
  intro p
  change (swap.u.lookup p).getD false ∈ Entry.options swap.u p
  rw [Entry.options]
  cases he : swap.u.lookup p <;> simp <;> split <;> simp

private theorem word : Entry.reads state 87=arcWord.take 86++[true] := by
  have h := held.fixed audit.1
  rwa [show (arcWord.take 86++[true]).length=87 by
    simp [arcWord]] at h

theorem prefix86 (i : Nat) (hi : i<86) :
    readColor state i=standardColor (95+i) := by
  have h := congrArg (fun l : List Bool => l[i]?) word
  change (Entry.reads state 87)[i]?=(arcWord.take 86++[true])[i]? at h
  rw [List.getElem?_append_left (by simp [arcWord];omega),List.getElem?_take_of_lt hi,
    Entry.reads,arcWord] at h
  rw [standardColor_eq_certifiedColor,Stencil.bits]
  simpa only [List.getElem?_map,List.getElem?_range (show i<87 by omega),
    List.getElem?_range (show i<104 by omega),Option.map_some,Option.some.injEq] using h

theorem mismatch : readColor state 86≠standardColor (95+86) := by
  have h := congrArg (fun l : List Bool => l[86]?) word
  change (Entry.reads state 87)[86]?=(arcWord.take 86++[true])[86]? at h
  rw [List.getElem?_append_right (by simp [arcWord]),Entry.reads,List.getElem?_map,
      List.getElem?_range (by decide),show (arcWord.take 86).length=86 by simp [arcWord]] at h
  change some (readColor state 86)=some true at h
  rw [Option.some.inj h,standardColor_eq_certifiedColor,Stencil.bits]
  decide +kernel

end Missing

theorem sharp (n : Nat) : ShortGuard n ↔ 87≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hn
    exact Missing.mismatch (h Missing.state Missing.axes Missing.finite
      (by intro hh; contradiction) rfl rfl rfl rfl Missing.clear
      (fun i hi => Missing.prefix86 i (by omega)) 86)
  intro hn s f _ hf hs hd hu hv hb hr
  exact reads87 hf hs hd hu hv hb (fun i hi => hr i (by omega))

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.enough87
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.reads87
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Missing.finite
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Missing.clear
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Missing.prefix86
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Missing.mismatch
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.sharp
