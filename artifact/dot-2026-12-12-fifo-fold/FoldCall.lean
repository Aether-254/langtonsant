import FoldControl

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s : State} {T P t a e r : Nat} {v : Point} {q : List Ticket}

theorem last_unique {X : Int} {i : Nat} (hi : LastEastCrossing s X i)
    (he : LastEastCrossing s X e) : i=e := by
  have h₁ : ¬ i<e := fun h => he.1.1 (hi.2 e h)
  have h₂ : ¬ e<i := fun h => hi.1.1 (he.2 i h)
  omega

theorem before_last {i : Nat} (hf : Flight s 0 i r) (he : LastEastCrossing s 0 e) :
    r≤e := by
  have h₁ : ¬ e<i := fun h => hf.enter.1 (he.2 i h)
  have h₂ : i≠e := by
    intro hi
    have hr := hf.positive
    exact Int.not_le_of_gt hf.back (he.2 r (by omega))
  exact hf.before_next he.1 (by omega)

/-- A right-cut exit either closes the tape with an empty queue or
consumes its oldest ticket. In the latter case the next recorded
position and heading come directly from the ticket. -/
theorem Panel.call (h : Panel s T P v 0) (hl : LastEastCrossing s 0 e)
    (c : Cursor s v t a q) (hx : (run s t).pos.1<v.1)
    (hu : v.1≤(run s (t+1)).pos.1) :
    (q=[] ∧ t=e+P ∧ row s t=row s a+v.2 ∧ eastEntries 0 s (t+1)=eastEntries 0 s t) ∨
    ∃ y z q' j, q=(y,z)::q' ∧ row s t=y+v.2 ∧ j<e+1+P ∧
      Gap s v.1 (t+1) j ∧ Cursor s v j a q' ∧
      eastEntries 0 s j=eastEntries 0 s t ∧
      (run s j).pos=(v.1-1,z+v.2) ∧ (run s j).dir=.west := by
  have hright : Crossing (0+v.1) s t := by
    rw [Int.zero_add]
    exact ⟨Int.not_le_of_gt hx,hu⟩
  have hm := h.advance
  obtain ⟨is,ht,hq⟩ := c.records
  rcases h.resolve hright with ⟨i,hi,hi',_,hrec,_⟩|⟨i,r,hj⟩
  · left
    rw [Int.zero_add,hq] at hrec
    obtain ⟨hli,ha⟩ := List.append_singleton_inj.mp
      (show is++[a]=[]++[i] from hrec)
    have h0 : q=[] := by subst is;cases ht;rfl
    have he := last_unique hi hl
    have htime : T≤i+1 := Nat.le_of_not_lt (fun h' =>
      Int.not_le_of_gt (h.far (i+1) (by omega)) hi.1.2)
    refine ⟨h0,by omega,?_,entries_skip (fun h' => h'.1 (c.here _ c.past (Nat.le_refl _)))⟩
    rw [ha,row,row,show t+1=i+1+P by omega]
    have hy := congrArg Prod.snd (h.shift (i+1) htime).1
    exact hy
  · right
    have hp := hj.fifo
    rw [Int.zero_add,hq] at hp
    cases ht with
    | nil =>
      have ha : a=i := (List.cons.inj hp).1
      have hr := hj.source.positive
      have hg := hj.completed
      exact (Int.not_le_of_gt hj.source.back (c.here r (by omega) (by omega))).elim
    | @cons k l ks qs hf ht =>
      obtain ⟨hk,htail⟩ := List.cons.inj hp
      subst k
      have hlr := hf.unique hj.source
      subst l
      have hre := before_last hj.source hl
      have fj := hj.target
      rw [Int.zero_add] at fj
      have hpos := fj.positive
      have hnext : ∀ k, a<k → k≤r+P → 0≤(run s k).pos.1 := by
        intro k hk hk'
        by_cases he : k≤t
        · exact c.here k hk he
        by_cases he' : k=r+P
        · rw [he',fj.landing.1];omega
        have := fj.abroad k (by omega) (by omega)
        omega
      have hentry : eastEntries 0 s (r+P)=eastEntries 0 s t :=
        entries_flat (by omega) (fun j hj hj' hc => hc.1
          (hnext j (by have := c.past;omega) (by omega)))
      have hland := hj.landing
      rw [Int.zero_add] at hland
      exact ⟨row s i,(run s r).pos.2,qs,r+P,rfl,
        (show row s t=row s i+v.2 from by have := congrArg Prod.snd hj.origin;exact this),
        by omega,⟨by omega,fun j hj hj' hh =>
          Int.not_le_of_gt hh.2 (fj.abroad j (by omega) hj')⟩,
        ⟨c.start,by have := c.past;omega,hnext,ks,ht,htail.symm⟩,hentry,hland⟩

#print axioms Panel.call

end LangtonsAnt.FreshPieces.Fold
