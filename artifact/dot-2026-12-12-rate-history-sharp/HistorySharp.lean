import HistoryCount

/-!
# Sharp delayed Hamming discrepancy on every unmodified trajectory
-/
namespace LangtonsAnt.FinitePassage.Span.History

/-- The comparison boxes agree in their recorded departures through R
    inclusive. The differing wall, and hence all error times, are
    existential. The trajectory itself never changes. -/
structure Extremal (s : State) (p q : Box) (R n : Nat) : Prop where
  shift : Shift p q n
  cost : gap p q=n
  tight : distance s p q 0=n
  same : ∀ t≤R, bit s p t=bit s q t
  exact : ∃ bad : List Nat, bad.Nodup ∧ bad.length=n ∧
    (∀ t, t∈bad ↔ bit s p t≠bit s q t) ∧ ∀ t∈bad, R<t
  caught : ∃ U≥R+1, ∀ t≥U, fronts s p t=fronts s q t

/-- z is the supplied prior box. The actual comparison uses two new,
    possibly larger thresholds: its hull through the arrival at R+1,
    and this hull padded outward on just one side by n. -/
theorem sharp (s : State) (z : Box) (R n : Nat) :
    ∃ q, Extremal s (fronts s z (R+1)) q R n := by
  obtain ⟨q,hq,hd,U,hU,he⟩ := crossing s z (R+1) n
  have hs := through hd hq.cost
  obtain ⟨hn,hl,hb⟩ := complete he
  refine ⟨q,hq,hq.cost,hs.1,hs.2,⟨_,hn,hl.trans hs.1,hb,?_⟩,
    U,hU,fun t ht => (coalesce he t ht).1⟩
  intro t ht
  exact Nat.lt_of_not_ge (fun ht' => (hb t).mp ht (hs.2 t ht'))

theorem legitimate {s : State} {z : Box} (h : Legit s z) (R n : Nat) :
    let p := fronts s z (R+1)
    Legit s p ∧ ∃ q, Legit s q ∧ Extremal s p q R n := by
  obtain ⟨q,hq⟩ := sharp s z R n
  have hp := (expands s z (R+1)).legit h
  exact ⟨hp,q,hq.shift.covers.legit hp,hq⟩

theorem finite {s : State} (h : FiniteSupport s.board) (R n : Nat) :
    ∃ p q, Legit s p ∧ Legit s q ∧ Extremal s p q R n := by
  obtain ⟨B,hB⟩ := seed_box h
  obtain ⟨hp,q,hq,he⟩ := legitimate (z:=⟨-B,B,-B,B⟩) hB.rectangle.ink R n
  exact ⟨_,q,hp,hq,he⟩

theorem isolated {s : State} {z : Box} (h : Legit s z) (R : Nat) :
    let p := fronts s z (R+1)
    ∃ q t, Legit s p ∧ Legit s q ∧ Shift p q 1 ∧ gap p q=1 ∧
      R<t ∧ ∀ i, bit s p i≠bit s q i ↔ i=t := by
  obtain ⟨hp,q,hq,he⟩ := legitimate h R 1
  obtain ⟨bad,_,hn,hb,ht⟩ := he.exact
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hn
  exact ⟨q,t,hp,hq,he.shift,he.cost,ht _ (List.mem_singleton.mpr rfl),
    fun i => (hb i).symm.trans List.mem_singleton⟩

theorem blank (R n : Nat) :
    ∃ p q, Legit LangtonsAnt.blank p ∧ Legit LangtonsAnt.blank q ∧
      Extremal LangtonsAnt.blank p q R n :=
  finite ⟨[],fun _ h => by contradiction⟩ R n

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.sharp
#print axioms LangtonsAnt.FinitePassage.Span.History.legitimate
#print axioms LangtonsAnt.FinitePassage.Span.History.finite
#print axioms LangtonsAnt.FinitePassage.Span.History.isolated
#print axioms LangtonsAnt.FinitePassage.Span.History.blank
