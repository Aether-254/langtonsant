import WheelActual

/-!
# A 313-word classification, including the blank trajectory
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

variable {s : State} {v : Point} {w : Nat → Bool} {T : Nat}

theorem standard_catalogue (h : StandardHighwayFrom s T v) :
    atlas.Nodup ∧ atlas.length=313 ∧
    (∀ w, Member s w ↔ w ∈ atlas) ∧
    (∀ m, (family m).Nodup ∧ (family m).length=104) ∧
    (∀ m w, w ∈ family m → (Common s w ↔ m=.full)) ∧
    ∀ w ∈ atlas, w≠silent → ∀ q, Cycle w q ↔ 104∣q :=
  ⟨atlas_exact.1,atlas_exact.2,fun _ => standard h,family_exact,
   fun _ _ => genuine h,fun _ hw => periods hw⟩

theorem legal_catalogue (h : StandardHighwayFrom s T v)
    (hs : FiniteSupport s.board) :
    (Legal s w ∧ ∃ q, 0<q ∧ Cycle w q) ↔ w ∈ atlas := by
  rw [←standard h]
  constructor
  · exact fun g => ⟨g.1.limit,g.2⟩
  rintro ⟨hl,q,hq,hc⟩
  exact ⟨(legal_iff hs hc hq).mp hl,q,hq,hc⟩

theorem blank_catalogue (w : Nat → Bool) :
    (Member blank w ↔ w ∈ atlas) ∧
    ((Legal blank w ∧ ∃ q, 0<q ∧ Cycle w q) ↔ w ∈ atlas) ∧
    ((Common blank w ∧ ∃ q, 0<q ∧ Cycle w q) ↔ w ∈ family .full) :=
  ⟨standard blank_standard,legal_catalogue blank_standard ⟨[],fun _ h => by contradiction⟩,
   common_periodic blank_standard⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.standard_catalogue
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.legal_catalogue
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.blank_catalogue
