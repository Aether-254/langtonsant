import RibbonRawInside

/-!
# The 39-unit allowance for an internal hop

If an intervening perpendicular pair and its four-step coast fit, the
outside portions of a hop of length at most gap+80 have at most 38
moves on the longitudinal axis. The middle contributes at most one.
The earlier mark on the same axis raises the width from 37 to 38
*before* the first of the two hop endpoints is counted.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

variable {s : State} {a b c d : Int} {t i l r j k n : Nat} {f : Nat → Prop} {z : Bool}

theorem inside_allowance (h : Opening s (j+i) z) (hp : i%2=1)
    (hi : i+gap z+4≤n) (hn : n≤gap z+80) : Forward s j n := by
  have he : (run s j).dir.horizontal≠(run s (j+i)).dir.horizontal := by
    rw [run_add,axis (run s j) i,ite_eq_right (by omega)]
    cases (run s j).dir.horizontal <;> decide
  have ht := travel (run s j).dir (run s j) i
  rw [←run_add,stride,ite_eq_left rfl] at ht
  have hx := transverse_unit he h.transverse
  have hc := transverse_coast h.coast (d:=(run s j).dir) (by rw [h.first.facing];exact he)
  rw [←run_add] at hc
  let p := i+gap z+4
  have hz := travel (run s j).dir (run s (j+i+gap z+4)) (n-p)
  rw [←run_add,show j+i+gap z+4+(n-p)=j+n by unfold p;omega] at hz
  have hu : stride (run s j).dir (run s (j+i+gap z+4)).dir (n-p) + i/2≤38 := by
    unfold stride p;split <;> omega
  unfold Forward
  unfold Reach at ht hz
  omega

theorem Interior.allowance (h : Interior f l r k)
    (hx : Opening s (t+clock 0 k+1) (kind k)) :
    Forward s (t+l+1) (r-l) := by
  have hh := h.clock_lt
  have hi := h.fits
  rw [show t+clock 0 k+1=t+l+1+(clock 0 k-l) by omega] at hx
  exact inside_allowance hx h.clock_odd (by omega) h.length

theorem Narrow.long (h : Narrow f t l s a b) (hc : Hop f l r)
    (hp : ∃ p<l, f p ∧ p%2=l%2) (ha : Forward s (t+l+1) (r-l)) :
    (r-l)%4=2 := by
  obtain ⟨p,hl,hf,he⟩ := hp
  have hu := (h.clock p).mpr ⟨hf,he⟩
  have hm := width_mono s a b (i:=t+p+1) (j:=t+l) (by omega)
  rw [width_step,hu,ite_eq_left rfl] at hm
  have hw := Nat.le_trans h.wide (width_mono s a b (Nat.le_add_right t p))
  have hr := hc.lt
  suffices Lag s a b (t+l) (r-l) from (this.linked h.cover).parity
  refine ⟨by omega,by omega,(h.clock _).mpr ⟨hc.left,rfl⟩,?_,?_,ha⟩
  · rw [show t+l+(r-l)=t+r by omega,h.clock]
    exact ⟨hc.right,hc.parity.symm⟩
  intro q hq hq'
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h.clock]
  exact fun h' => hc.clear _ (by omega) (by omega) h'.2 h'.1

private theorem axis_iff (s : State) (t l i : Nat) :
    arrivalX s (t+i)=arrivalX s (t+l) ↔ i%2=l%2 := by
  rw [arrival_shift,arrival_shift]
  cases he : arrivalX s t <;> split <;> split <;> simp <;> omega

theorem Patch.grammar (h : Patch (recorded s a b c d t)) (hs : InkRectangle s a b c d)
    (hw : Broad s a b c d t) : Grammar (cropped (recorded s a b c d t)) := by
  apply small_or_long hw.1 (narrow hs hw) Hop.complete
  intro l r hq hL
  obtain ⟨k,hk,hk'⟩ := h.interior hq hL
  have hf := hk'.allowance (h.opening hs hw hk)
  cases he : arrivalX s (t+l)
  · apply Narrow.long _ hq.complete hk'.prev (hf.rotate .east) (a:=c) (b:=d)
    refine ⟨fun p hb => (hs (rotatePoint (inverseRotation .east) p) hb).2,hw.2.2,?_⟩
    intro i
    rw [(record_axes s a b c d _).2,Bool.and_eq_true,Bool.not_eq_true',
      ←axis_iff s t l i,he]
  apply Narrow.long _ hq.complete hk'.prev hf (a:=a) (b:=b)
  refine ⟨fun p hb => (hs p hb).1,hw.2.1,?_⟩
  intro i
  rw [(record_axes s a b c d _).1,Bool.and_eq_true,←axis_iff s t l i,he]

theorem recover_broad (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    checkEnd (bits s a b c d t)=true ↔ EndPanel s a b c d t := by
  rw [checkEnd_spec]
  constructor
  · rintro ⟨hp,hh,ht⟩
    have hc : Patch (cropped (recorded s a b c d t)) := by
      intro i hi ha
      rw [cropped,hi,hp i hi ha]
      simp
    refine ⟨?_,hh,ht⟩
    intro i hi
    have hx := hc.decode (hp.grammar hs hw) i hi
    exact ⟨fun he => hx.mp ⟨he,hi⟩,fun he => (hx.mpr he).1⟩
  intro h
  exact ⟨fun i hi _ => h.base i hi,h.ten,h.thirtyFive⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.inside_allowance
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Interior.allowance
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Narrow.long
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.grammar
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.recover_broad
