import RepriseClock

/-!
# An eventual physical period for every varying-observer limit
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Wheel

def dropAt (w : Nat → Bool) (b : Nat) := fun i => w (b+i)

/-- Arbitrarily late repeats of each initial prefix; no gap bound. -/
def Recurrent (w : Nat → Bool) := ∀ n A, ∃ b≥A, ∀ i<n, w (b+i)=w i

variable {w : Nat → Bool} {s : State} {v : Point} {T P U b : Nat}

theorem Delay.lane (h : Delay w U P) (r : Nat) :
    ∃ V≥U, ∀ i≥V, i%2=r → w (i+P)=w i := by
  by_cases hm : ∃ j≥U, j%2=r ∧ w j=true
  · obtain ⟨j,hj,hr,hb⟩ := hm
    exact ⟨j,hj,fun i hi hg => h.after j hj hb i hi (hg.trans hr.symm)⟩
  have hp := h.pair
  have hf (j : Nat) (hj : U≤j) (hr : j%2=r) : w j=false :=
    Bool.eq_false_iff.mpr (fun hb => hm ⟨j,hj,hr,hb⟩)
  exact ⟨U,Nat.le_refl _,fun i hi he =>
    (hf (i+P) (by omega) (by omega)).trans (hf i hi he).symm⟩

theorem Delay.settles (h : Delay w U P) : ∃ V≥U, Cycle (dropAt w V) P := by
  obtain ⟨B,hB,h₀⟩ := h.lane 0
  obtain ⟨C,hC,h₁⟩ := h.lane 1
  refine ⟨max B C,by omega,fun i => ?_⟩
  dsimp only [dropAt]
  rw [←Nat.add_assoc]
  by_cases hg : (max B C+i)%2=0
  · exact h₀ _ (by omega) hg
  exact h₁ _ (by omega) (by omega)

theorem drop_limit (hw : Limit s w) (b : Nat) : Limit s (dropAt w b) := by
  intro n
  obtain ⟨t,p,he⟩ := hw (b+n)
  exact ⟨t+b,p,fun i hi => (congrArg (bit s p) (Nat.add_assoc t b i)).trans
    (he _ (by omega))⟩

theorem tail_member (hh : HighwayFrom s T P v) (hp : 0<P) (hw : Limit s w) :
    ∃ V, Member s (dropAt w V) ∧ Cycle (dropAt w V) P := by
  obtain ⟨U,he⟩ := delay hh hp
  obtain ⟨V,_,hc⟩ := (he w hw).settles
  exact ⟨V,⟨drop_limit hw V,P,hp,hc⟩,hc⟩

theorem recurrent_restore (hr : Recurrent w) (hc : Cycle (dropAt w b) P) :
    Cycle w P := by
  intro i
  obtain ⟨t,ht,he⟩ := hr (i+P+1) b
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [←he (i+P) (by omega),←he i (by omega)]
  simpa only [dropAt,Nat.add_assoc] using hc (g+i)

theorem recurrent_cycle (hh : HighwayFrom s T P v) (hp : 0<P)
    (hr : Recurrent w) (hw : Limit s w) : Cycle w P := by
  obtain ⟨_,_,hc⟩ := tail_member hh hp hw
  exact recurrent_restore hr hc

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.lane
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Delay.settles
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.drop_limit
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.tail_member
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.recurrent_restore
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.recurrent_cycle
