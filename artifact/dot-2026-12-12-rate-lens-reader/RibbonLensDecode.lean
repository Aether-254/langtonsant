import RibbonLensSeed

/-!
# Total finite decoder for the first 100 full-panel Hamming scores

For length n ≤ 104, none is exactly absence of a binary word
producing the supplied scores. A successful answer need not be
physically realizable. Lengths above 104 are rejected.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def materialize (a : Array Nat) (p : Fin 100) := (a[p.val]?).getD 0

def compatible (n : Nat) (e : Card) (v : Array Bool) :=
  (List.finRange 100).all (fun p => card (word v) n p == e p)

def candidates (n : Nat) (e : Card) :=
  let a := boxes n e
  (List.range 16).map (candidate n a)

def decode (n : Nat) (e : Card) : Option (Array Bool) :=
  if n≤104 then
    let c := materialize (Array.ofFn e)
    (candidates n c).find? (compatible n c)
  else none

variable {n : Nat} {e : Card} {v : Array Bool}

theorem materialize_eq (e : Card) : materialize (Array.ofFn e)=e := by
  funext p
  simp only [materialize,Array.getElem?_ofFn,dite_eq_left p.isLt,Option.getD_some]

theorem compatible_iff :
    compatible n e v=true ↔ card (word v) n=e := by
  simp only [compatible,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h => funext (fun p => h p (List.mem_finRange _)),fun h p _ => congrFun h p⟩

theorem agrees {f g : Nat → Bool} (he : ∀ i<n, f i=g i) :
    card f n=card g n := by
  funext p
  simp only [card,cost,count,Nat.zero_add]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [he i (List.mem_range.mp hi)]

theorem decode_sound (hd : decode n e=some v) :
    n≤104 ∧ v.size=n ∧ card (word v) n=e := by
  rw [decode,materialize_eq] at hd
  split at hd
  · refine ⟨by assumption,?_,compatible_iff.mp (List.find?_some hd)⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hd)
    exact Array.size_ofFn
  contradiction

theorem decode_complete (hn : n≤104) (f : Nat → Bool) :
    ∃ v, decode n (card f n)=some v := by
  rw [decode,ite_eq_left hn,materialize_eq]
  cases h : (candidates n (card f n)).find? (compatible n (card f n)) with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have he := List.find?_eq_none.mp h
    have hh := (four_card f hn).1
    exact False.elim (he _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hh,rfl⟩)
      (compatible_iff.mpr (agrees (fun _ hi => bit_card f hn hi))))

theorem decode_none :
    decode n e=none ↔ 104<n ∨ ¬∃ f, card f n=e := by
  constructor
  · intro hd
    by_cases h : 104<n
    · exact Or.inl h
    refine Or.inr ?_
    rintro ⟨f,rfl⟩
    obtain ⟨v,hv⟩ := decode_complete (by omega : n≤104) f
    rw [hd] at hv
    contradiction
  intro hh
  cases hd : decode n e with
  | none => rfl
  | some v =>
    obtain ⟨hn,_,hv⟩ := decode_sound hd
    exact False.elim (hh.elim (fun _ => by omega) (fun h => h ⟨word v,hv⟩))

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.materialize_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.compatible_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.agrees
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_sound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_complete
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.decode_none
