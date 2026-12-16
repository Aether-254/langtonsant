import RibbonFour

/-!
# Four tags are necessary even to recover the portal heading
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

/-- True selects the 96-probe guarded test, false the 168-probe test. -/
def accepts (small : Bool) (s : State) (a b c d : Int) (t : Nat) : Prop :=
  if small then Broad s a b c d t ∧ Probe.checkEnd (Probe.bits s a b c d t)=true
  else Probe.bare (Probe.bits s a b c d t)=true

def portal (small : Bool) (t : Nat) : Nat := if small then t+417 else t+2291

private theorem at_four {k : Nat} (g : Fin k → Direction) (h : ∀ q, ∃ i, g i=q) :
    4≤k := by
  obtain ⟨a,ha⟩ := h .east
  obtain ⟨b,hb⟩ := h .west
  obtain ⟨c,hc⟩ := h .north
  obtain ⟨d,hd⟩ := h .south
  have inj {i j : Fin k} (hu : g i≠g j) : i.val≠j.val :=
    fun he => hu (congrArg g (Fin.ext he))
  have ab := inj (i:=a) (j:=b) (by rw [ha,hb];decide)
  have ac := inj (i:=a) (j:=c) (by rw [ha,hc];decide)
  have ad := inj (i:=a) (j:=d) (by rw [ha,hd];decide)
  have bc := inj (i:=b) (j:=c) (by rw [hb,hc];decide)
  have bd := inj (i:=b) (j:=d) (by rw [hb,hd];decide)
  have cd := inj (i:=c) (j:=d) (by rw [hc,hd];decide)
  omega

/-- Even given the absolute panel time, the complete absolute frame at
the portal, and the *entire infinite untagged record word*, at least
four auxiliary tag values are needed to determine the portal heading.
No initial envelope or head data are arguments of the decoder. The
selection of the tag is unrestricted and need not be computable. -/
theorem heading_cost {k K : Nat} {small : Bool}
    (g : Nat → Survey → (Nat → Bool) → Fin k → Direction)
    (h : ∀ (s : State) (a b c d : Int) (t : Nat), K≤t →
      InkRectangle s a b c d → accepts small s a b c d t →
      ∃ i, g t (survey s a b c d (portal small t)) (record s a b c d) i=
        (run s (portal small t)).dir) : 4≤k := by
  obtain ⟨t,ht,f,w,_,hp,_,hw⟩ := four_headings K
  let u := if small then t+1874 else t
  have hu : K≤u := by unfold u;split <;> omega
  have he : portal small u=t+2291 := by
    cases small <;> simp [portal,u]
  apply at_four (g u f w)
  intro q
  obtain ⟨s,a,b,c,d,hs,hr,hf,hd⟩ := (hw q).extract
  have hp' : Probe.bare (Probe.bits s a b c d t)=true := by
    unfold Probe.bits
    rw [hr];exact hp
  have hm : accepts small s a b c d u := by
    have hl := Probe.bare_iff.mp hp'
    cases small
    · exact hp'
    exact ⟨hl.1.broad,hl.2⟩
  have hi := h s a b c d u hu hs hm
  rw [he,hf,hr,hd] at hi
  exact hi

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.heading_cost
