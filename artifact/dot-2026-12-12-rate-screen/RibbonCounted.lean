import RibbonWatch

/-!
# Counting positive ticks before a sparse panel

There are no negative tests in this part. Additional records in the
lead-in can only improve the width bound. The two phases of axes are
determined by time parity, without specifying which one is horizontal.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def first (s : State) (a b c d : Int) (t n : Nat) : Prop :=
  ∀ i<104*n, beat i → record s a b c d (t+2+i)=true

def gained (s : State) (a b : Int) (t n : Nat) :=
  1+2*n≤width s a b (t+2+104*n)

variable {s : State} {a b c d : Int} {t n : Nat}

theorem left_gain (hn : 0<n) (h : ∀ i<104*n,
    beat i → i%2=0 → newColumn s a b (t+2+i)=true) : gained s a b t n := by
  apply paired_gain (t:=t+2) (m:=1) (n:=n) (l:=14) (by decide) (by decide)
    (one_column s a b t) _ (by omega)
  intro i hi
  rw [Nat.add_assoc (t+2) _ 14]
  exact ⟨h _ (by omega) (by unfold beat;omega) (by omega),
    h _ (by omega) (by unfold beat;omega) (by omega)⟩

theorem right_gain (hn : 0<n) (h : ∀ i<104*n,
    beat i → i%2≠0 → newColumn s a b (t+2+i)=true) : gained s a b t n := by
  have hw := Nat.le_trans (one_column s a b t) (width_mono s a b (show t+2≤t+2+47 by omega))
  apply paired_gain (t:=t+2+47) (m:=1) (n:=n) (l:=10) (by decide) (by decide) hw _ (by omega)
  intro i hi
  rw [Nat.add_assoc (t+2) 47,Nat.add_assoc (t+2) _ 10]
  exact ⟨h _ (by omega) (by unfold beat;omega) (by omega),
    h _ (by omega) (by unfold beat;omega) (by omega)⟩

theorem first.gain (h : first s a b c d t n) (hn : 0<n) :
    gained s a b t n ∧ gained (rotateState .east s) c d t n := by
  have hx (i : Nat) (hi : i<104*n) (hp : beat i) : newColumn s a b (t+2+i)=true ↔
      arrivalX s (t+2+i)=true := by
    rw [(record_axes s a b c d _).1,Bool.and_eq_true,h i hi hp];simp
  have hy (i : Nat) (hi : i<104*n) (hp : beat i) :
      newColumn (rotateState .east s) c d (t+2+i)=true ↔ (!arrivalX s (t+2+i))=true := by
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,h i hi hp];simp
  cases he : arrivalX s (t+2)
  · exact ⟨right_gain hn (fun i hi hp hu => by rw [hx i hi hp,arrival_shift,he];simp [hu]),
      left_gain hn (fun i hi hp hu => by rw [hy i hi hp,arrival_shift,he];simp [hu])⟩
  exact ⟨left_gain hn (fun i hi hp hu => by rw [hx i hi hp,arrival_shift,he];simp [hu]),
    right_gain hn (fun i hi hp hu => by rw [hy i hi hp,arrival_shift,he];simp [hu])⟩

theorem first.ready (h : first s a b c d t 23) : Ready s a b c d (t+2394) :=
  ⟨by omega,h.gain (by decide)⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.left_gain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.right_gain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.first.gain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.first.ready
