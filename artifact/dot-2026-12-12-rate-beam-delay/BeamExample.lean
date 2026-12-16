import BeamDelay

/-!
# The fixed blank standard highway has no uniform elapsed-time cutoff over enclosures
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

variable {v : View} {U P T N x y : Nat}

theorem Delay.later (h : Delay v U P (T-U+N) x y) (ht : U≤T) :
    Delay v T P N x y := by
  have hu : U+(T-U+N)=T+N := by omega
  have ha := h.surprise
  have hb := h.onward
  rw [hu] at ha hb
  exact ⟨fun t h1 h2 => h.early t (by omega) (by omega),
    fun t h1 h2 => h.same t (by omega) (by omega),ha,
    fun t h1 => h.late t (by omega),hb⟩

/-- All the boards here are the *same* blank board. Only c,d change. -/
theorem blank_delays :
    ∃ A≥12080+104, ∀ T≥A, ∀ N, ∃ c d : Int,
      c≤0 ∧ 0≤d ∧ InkRectangle blank 0 0 c d ∧
      Delay ⟨blank,0,0,c,d⟩ T 104 N 2 2 := by
  let v : View := ⟨blank,0,0,0,0⟩
  have hl : v.Legit := by intro p hp;cases hp
  obtain ⟨A,ha,hm⟩ := delayed (v:=v) blank_standard.1 (by decide)
  refine ⟨A,ha,?_⟩
  intro T ht N
  let R := A+(T-A+N)+104
  have he := edge_initial (fun n => (run v.yaw.s n).pos.1) 0 R
  have hw := edge_initial (fun n => -(run v.yaw.s n).pos.1) (-0) R
  refine ⟨v.yaw.lo R,v.yaw.hi R,?_,?_,screen_legit hl R,(hm (T-A+N)).later ht⟩
  · change -edge (fun n => -(run v.yaw.s n).pos.1) (-0) R≤0
    omega
  exact he

/-- For every elapsed-time target B, and every proposed number N of
successful 104-shift comparisons, even a positive two-mark first period
does not guarantee a clock from the comparison onset. -/
theorem no_elapsed_cutoff (B N : Nat) :
    ∃ T≥B, ∃ c d : Int, c≤0 ∧ 0≤d ∧ InkRectangle blank 0 0 c d ∧
      (events blank 0 0 c d T 104).length=2 ∧
      (∀ t≥T, t<T+N → record blank 0 0 c d (t+104)=record blank 0 0 c d t) ∧
      ¬SignalCycle blank 0 0 c d T 104 ∧
      SignalCycle blank 0 0 c d (T+N+104) 104 := by
  obtain ⟨A,_,h⟩ := blank_delays
  obtain ⟨c,d,hc,hd,hl,hw⟩ := h (A+B) (by omega) N
  exact ⟨A+B,by omega,c,d,hc,hd,hl,hw.early _ (Nat.le_refl _) (by omega),
    hw.same,hw.not_cycle (by omega),hw.onward⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Delay.later
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.blank_delays
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.no_elapsed_cutoff
