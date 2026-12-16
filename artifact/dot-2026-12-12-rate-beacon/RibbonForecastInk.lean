import RibbonVisitTimes

/-!
# Ink on every future queried site, including before its first query.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- Parity of flips strictly before offset j. -/
def Beacon.oddVisits (b : Beacon) (p : Point) (j : Nat) : Bool :=
  decide (((b.times p).filter (fun i => decide (i<j))).length%2=1)

/-- Infer the board at any offset j from a known read at offset i.
The queried site need not have been reached yet at time j. -/
def Beacon.ink (b : Beacon) (p : Point) (j : Nat) : Option Bool :=
  match (b.times p).head? with
  | none => none
  | some i => some ((certifiedColor (95+i) ^^ b.oddVisits p i) ^^ b.oddVisits p j)

private theorem count_step (l : List Nat) (hl : l.Nodup) (n : Nat) :
    (l.filter fun i => decide (i<n+1)).length=
    (l.filter fun i => decide (i<n)).length+(if n∈l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    specialize ih hl
    simp only [List.filter_cons,List.mem_cons,decide_eq_true_eq]
    by_cases he : n=i
    · subst i
      rw [ite_eq_right hi] at ih
      simp only [Nat.lt_succ_self,Nat.lt_irrefl,ite_true,ite_false,List.length_cons,
        true_or,ih,Nat.add_zero]
    simp only [or_iff_right he]
    by_cases h : i<n
    · rw [ite_eq_left (show i<n+1 by omega),ite_eq_left h,List.length_cons,
        List.length_cons];omega
    rw [ite_eq_right (show ¬i<n+1 by omega),ite_eq_right h,ih]

theorem Beacon.odd_step (b : Beacon) (p : Point) (n : Nat) :
    b.oddVisits p (n+1)=if n∈b.times p then !(b.oddVisits p n) else b.oddVisits p n := by
  rw [oddVisits,oddVisits,count_step _ (b.nodup p)]
  by_cases hm : n∈b.times p
  · rw [ite_eq_left hm,ite_eq_left hm,Bool.eq_iff_iff,decide_eq_true_eq,
      Bool.not_eq_true',Bool.eq_false_iff]
    simp only [ne_eq,decide_eq_true_eq]
    omega
  rw [ite_eq_right hm,ite_eq_right hm,Nat.add_zero]

variable {s : State} {a b c d : Int} {t : Nat}

theorem EndPanel.delta (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (p : Point) (n : Nat) :
    (run s (t+417+n)).board p=
      ((run s (t+417)).board p ^^ (observe s t).oddVisits p n) := by
  induction n with
  | zero =>
    have hz : (observe s t).oddVisits p 0=false := by
      have ee : ∀ l : List Nat, (l.filter fun _ => false)=[] := by
        intro l
        induction l with
        | nil => rfl
        | cons i l il => simp [il]
      simp [Beacon.oddVisits,ee]
    rw [hz,Bool.xor_false,Nat.add_zero]
  | succ n ih =>
    rw [←Nat.add_assoc,run_succ,Beacon.odd_step]
    change flip _ _ p=_
    rw [flip,ih]
    by_cases he : (run s (t+417+n)).pos=p
    · rw [ite_eq_left he.symm,ite_eq_left ((h.times proof hs hw p n).mpr he)]
      cases (run s (t+417)).board p <;> cases (observe s t).oddVisits p n <;> rfl
    rw [ite_eq_right (Ne.symm he),ite_eq_right (fun h' => he ((h.times proof hs hw p n).mp h'))]

theorem EndPanel.ink (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (p : Point) (n : Nat) :
    (observe s t).ink p n=
      if ((observe s t).times p).isEmpty then none else some ((run s (t+417+n)).board p) := by
  unfold Beacon.ink
  cases hts : (observe s t).times p with
  | nil => rfl
  | cons i tail =>
    have hi : i∈(observe s t).times p := by rw [hts];simp
    have he := (h.times proof hs hw p i).mp hi
    have hc := h.color proof hs hw i
    rw [readColor,he,h.delta proof hs hw] at hc
    simp only [List.head?_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    rw [←hc,h.delta proof hs hw,Bool.xor_assoc _ _ ((observe s t).oddVisits p i),Bool.xor_self,Bool.xor_false]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Beacon.odd_step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.delta
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.ink
