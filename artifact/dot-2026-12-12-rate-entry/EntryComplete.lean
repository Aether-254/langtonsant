import EntrySymbol

/-!
# Completeness of the symbolic first-entry calculation

An accepted branch is realized on a finite board. Starting at its
last memory, fill unconstrained cells white and undo each step with
the branch's specified color. Newest associations shadow older ones.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

private def ink (u : Memory) (q : Point) : Bool := (u.lookup q).getD false

private theorem filled (u : Memory) (p : Point) (d : Direction) :
    Valid u ⟨ink u,p,d⟩ := by
  intro q
  change ink u q∈options u q
  unfold options ink
  cases he : u.lookup q with
  | some c => simp
  | none => by_cases hh : 0≤q.1 <;> simp [hh]

private theorem finite_ink (u : Memory) : FiniteSupport (ink u) := by
  refine ⟨u.map Prod.fst,?_⟩
  intro q h
  unfold ink at h
  cases he : u.lookup q with
  | none => simp [he] at h
  | some b =>
    obtain ⟨l,r,hr,_⟩ := List.lookup_eq_some_iff.mp he
    simp [hr]

private theorem finite_flip {b : Board} (h : FiniteSupport b) (p : Point) :
    FiniteSupport (flip b p) := by
  obtain ⟨ps,ht⟩ := h
  refine ⟨p::ps,?_⟩
  intro q hq
  by_cases he : q=p
  · exact List.mem_cons.mpr (.inl he)
  rw [flip,ite_eq_right he] at hq
  exact List.mem_cons_of_mem _ (ht q hq)

theorem words_complete {n : Nat} {p : Point} {d : Direction} {u : Memory}
    {z : List Bool × Int} (h : z∈words n p d u) :
    ∃ s : State, s.pos=p ∧ s.dir=d ∧ Valid u s ∧ FiniteSupport s.board ∧
      (∀ i<n, (run s i).pos.1≤0) ∧ (run s n).pos.1=1 ∧ (reads s n,(run s n).pos.2)=z := by
  induction n generalizing p d u z with
  | zero =>
    rw [words] at h
    split at h
    next hp =>
      refine ⟨⟨ink u,p,d⟩,rfl,rfl,filled _ _ _,finite_ink _,fun i hi => ?_,hp,?_⟩
      · omega
      · exact (List.mem_singleton.mp h).symm
    next => contradiction
  | succ n ih =>
    rw [words] at h
    split at h
    next hp =>
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      obtain ⟨t,ht,hd,hv,hf,hb,he,rfl⟩ := ih hw
      have hcol : t.board p= !c := by
        have := hv p
        simpa [options] using this
      let s : State := ⟨flip t.board p,p,d⟩
      have hread : s.board s.pos=c := by
        change flip t.board p p=c
        rw [flip_same,hcol,Bool.not_not]
      have hs : step s=t := by
        rw [step,hread]
        simp only [s,flip_twice]
        rw [←ht,←hd]
      have hr (i : Nat) : run s (i+1)=run t i := by
        rw [Nat.add_comm i 1,run_add]
        change run (step s) i=_
        rw [hs]
      refine ⟨s,rfl,rfl,?_,finite_flip hf p,?_,by rw [hr];exact he,?_⟩
      · intro q
        by_cases hq : q=p
        · subst q;exact hread.symm ▸ hc
        change flip t.board p q∈_
        rw [flip,ite_eq_right hq]
        have hq' := hv q
        simpa only [options,List.lookup_cons,beq_eq_false_iff_ne.mpr hq] using hq'
      · rintro (_|i) hi
        · exact hp.1
        rw [hr];exact hb _ (by omega)
      · rw [reads_cons,hr,hs,hread]
    next => contradiction

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.words_complete
