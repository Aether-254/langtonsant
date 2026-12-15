import RibbonNeighbors

/-!
# One wrong bit cannot be isolated inside the guarded panel

No global simulation is involved. The physical input is exactly
ParityCheck on the untagged record train. This is a constraint on
the actual records; arbitrary errors in an external observation
device are not being corrected.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
variable {i j l r : Nat} {f : Nat → Prop}

theorem Bracket.force (h : Bracket i l r) (hc : ParityCheck f)
    (hh : ∀ j<611, j≠i → j%2=i%2 → i≤j+94 → j≤i+94 → (f j ↔ beat (14+j))) : f i ↔ beat (14+i) := by
  obtain ⟨hl,hr,hu,hd₁,hd₂,hw,hx,hy,ha,hb,⟨hp,hq⟩,hn⟩ := h
  have h₁ := (hh l (by omega) (by omega) hx (by omega) (by omega)).mpr ha
  have h₂ := (hh r hu (by omega) hy.symm (by omega) (by omega)).mpr hb
  have h₃ (j : Nat) (hj : l<j) (hk : j<r) (he : j%2=i%2) (hd : j≠i) :
      ¬f j := fun hm => hn j hj hk he hd ((hh j (by omega) hd he (by omega) (by omega)).mp hm)
  constructor
  · intro hi
    have h₄ := hc l i hl (by omega) hx h₁ hi
      (fun j hj hk he => h₃ j hj (by omega) (he.trans hx) (by omega))
    have h₅ := hc i r hr (by omega) hy hi h₂
      (fun j hj hk he => h₃ j (by omega) hk he (by omega))
    apply Classical.byContradiction
    intro he
    have := hq he
    omega
  intro hi
  apply Classical.byContradiction
  intro he
  have h₄ := hc l r (by omega) hw (hx.trans hy) h₁ h₂ (by
    intro j hj hk hq'
    by_cases hd : j=i
    · exact hd.symm ▸ he
    exact h₃ j hj hk (hq'.trans hx) hd)
  have := hp hi
  omega

private theorem single {xs : List Nat} (hw : xs.length≤1) (hi : i∈xs) (hj : j∈xs) :
    i=j := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.length_cons] at hw
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    rw [hx,List.mem_singleton] at hi hj
    exact hi.trans hj.symm

variable {s : State} {a b c d : Int} {t p n : Nat}

theorem errors_unique (h : errors s a b c d t p n≤1)
    (hi : i<n) (hj : j<n)
    (he : ¬(record s a b c d (t+i)=true ↔ beat (p+i)))
    (hf : ¬(record s a b c d (t+j)=true ↔ beat (p+j))) : i=j := by
  apply single h
  · rw [List.mem_filter,List.mem_range,bne_iff_ne,Ne,Bool.eq_iff_iff,pulse,decide_eq_true_eq]
    exact ⟨hi,he⟩
  rw [List.mem_filter,List.mem_range,bne_iff_ne,Ne,Bool.eq_iff_iff,pulse,decide_eq_true_eq]
  exact ⟨hj,hf⟩

def Separated (s : State) (a b c d : Int) (t : Nat) : Prop :=
  ∀ i<611, ∀ j<611, i≠j → i%2=j%2 → i≤j+94 → j≤i+94 →
    (record s a b c d (t+i)=true ↔ beat (14+i)) ∨
    (record s a b c d (t+j)=true ↔ beat (14+j))

theorem Separated.restore (h : Separated s a b c d t) (hs : InkRectangle s a b c d)
    (hw : WideAt s a b c d t) : Shorter s a b c d (t+90) := by
  intro i hi
  obtain ⟨l,r,hb⟩ := neighbors (90+i) (by omega) (by omega)
  have hh : record s a b c d (t+(90+i))=true ↔ beat (14+(90+i)) := by
    apply Classical.byContradiction
    intro he
    apply he
    apply hb.force (hw.check hs)
    intro j hj hn hp hu hv
    exact (h j hj (90+i) (by omega) hn hp hv hu).resolve_right he
  rw [Nat.add_assoc,hh,beat,beat]
  omega

theorem one_separated (h : errors s a b c d t 14 611≤1) :
    Separated s a b c d t := by
  intro i hi j hj hn _ _ _
  by_cases he : record s a b c d (t+i)=true ↔ beat (14+i)
  · exact .inl he
  exact .inr (Classical.byContradiction fun hf => hn (errors_unique h hi hj he hf))

theorem restore (h : errors s a b c d t 14 611≤1) (hs : InkRectangle s a b c d)
    (hw : WideAt s a b c d t) : Shorter s a b c d (t+90) :=
  (one_separated h).restore hs hw

theorem guarded (h : errors s a b c d t 14 611≤1) (hs : InkRectangle s a b c d)
    (hw : WideAt s a b c d t) (proof : Routes) :
    (∀ i, record s a b c d (t+90+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+516) v := by
  have hu := hw.later (Nat.le_add_right t 90)
  have hx : Broad s a b c d (t+90) := by
    obtain ⟨hx,hy⟩ := hu
    unfold Broad
    omega
  exact ⟨(restore h hs hw).forever proof hs hx,(restore h hs hw).standard proof hs hx⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Bracket.force
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.errors_unique
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Separated.restore
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.one_separated
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.restore
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.guarded
