import RecordAxes

/-!
# What an untagged finite period can hide

For unequal coordinate speeds, a period of the record signal must be
even. Such a period preserves the counts of horizontal and vertical
records separately. In particular, for coprime unequal drift magnitudes
every eventual record period is a multiple of the physical period.
-/
namespace LangtonsAnt.FinitePassage.Span
variable {s : State} {a b c d : Int} {U q T t P : Nat} {v : Point}

private theorem width_blocks {s : State} {a b : Int} {P m W : Nat}
    (h : ∀ r≥W, width s a b (r+P)=width s a b r+m)
    (ht : W≤T) (k : Nat) : rise s a b T (P*k)=k*m := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.mul_succ,rise_add,ih,Nat.succ_mul]
    have he := h (T+P*k) (by omega)
    unfold rise
    omega

theorem axis_mass (h : ∀ r≥U, newColumn s a b (r+q)=newColumn s a b r)
    (hq : 0<q) (hh : HighwayFrom s t P v) (ht : U≤T) :
    P*rise s a b T q=q*v.1.natAbs := by
  obtain ⟨w,_,hc⟩ := width_transport hh a b
  have hw := Nat.le_mul_of_pos_left w hq
  have hsame : rise s a b (T+q*w) q=rise s a b T q := by
    have he := rise_repeat h ht (w+1)
    rw [Nat.mul_succ,rise_add,rise_repeat h ht,Nat.succ_mul] at he
    omega
  have he := width_blocks hc (T:=T+q*w) (by omega) q
  rw [Nat.mul_comm P q,rise_repeat h (by omega),hsame] at he
  exact he

theorem SignalCycle.odd_diagonal (h : SignalCycle s a b c d U q)
    (ho : q%2≠0) (hh : HighwayFrom s t P v) :
    v.1.natAbs=v.2.natAbs := by
  obtain ⟨x,_,hx⟩ := width_transport hh a b
  obtain ⟨y,_,hy⟩ := width_transport (hh.rotate .east) c d
  let u := U+x+y
  have hs : ∀ r≥U, newColumn s a b (r+q)=newColumn (rotateState .east s) c d r :=
    fun r hr => by have ht := (h.axes hr).1;rw [ite_eq_right ho] at ht;exact ht
  have he := rise_shift hs (show U≤u by unfold u;omega) P
  have hi := width_blocks hx (show x≤u+q by unfold u;omega) 1
  have hj := width_blocks hy (show y≤u by unfold u;omega) 1
  rw [Nat.mul_one,Nat.one_mul] at hi hj
  rw [hi,hj] at he
  exact he

theorem SignalCycle.even_mass (h : SignalCycle s a b c d U q) (hq : 0<q)
    (he : q%2=0) (hh : HighwayFrom s t P v) (ht : U≤T) :
    P*rise s a b T q=q*v.1.natAbs ∧
    P*rise (rotateState .east s) c d T q=q*v.2.natAbs := by
  have hx : ∀ r≥U, newColumn s a b (r+q)=newColumn s a b r :=
    fun r hr => by have hn := (h.axes hr).1;rw [ite_eq_left he] at hn;exact hn
  have hy : ∀ r≥U, newColumn (rotateState .east s) c d (r+q)=
      newColumn (rotateState .east s) c d r :=
    fun r hr => by have hn := (h.axes hr).2;rw [ite_eq_left he] at hn;exact hn
  exact ⟨axis_mass hx hq hh ht,axis_mass hy hq (hh.rotate .east) ht⟩

theorem SignalCycle.even_divides (h : SignalCycle s a b c d U q) (hq : 0<q)
    (he : q%2=0) (hh : HighwayFrom s t P v) :
    P ∣ q*Nat.gcd v.1.natAbs v.2.natAbs := by
  obtain ⟨hx,hy⟩ := h.even_mass hq he hh (Nat.le_refl U)
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd ⟨_,hx.symm⟩ ⟨_,hy.symm⟩

theorem SignalCycle.twice_divides (h : SignalCycle s a b c d U q) (hq : 0<q)
    (hh : HighwayFrom s t P v) : P ∣ (2*q)*Nat.gcd v.1.natAbs v.2.natAbs := by
  have h₂ : SignalCycle s a b c d U (2*q) :=
    fun r hr => by rw [Nat.two_mul,←Nat.add_assoc,h _ (by omega),h _ hr]
  exact h₂.even_divides (by omega) (by omega) hh

theorem SignalCycle.primitive (h : SignalCycle s a b c d U q) (hq : 0<q)
    (hh : HighwayFrom s t P v) (hne : v.1.natAbs≠v.2.natAbs)
    (hcop : Nat.Coprime v.1.natAbs v.2.natAbs) :
    P ∣ q := by
  have he : q%2=0 := Classical.byContradiction fun ho => hne (h.odd_diagonal ho hh)
  simpa only [hcop.gcd_eq_one,Nat.mul_one] using h.even_divides hq he hh

/-- No smaller positive eventual period of even the *untagged*
signal, regardless of how late its repetition starts. -/
theorem primitive_signal (hh : HighwayFrom s t P v) (hp : 0<P)
    (hne : v.1.natAbs≠v.2.natAbs) (hcop : Nat.Coprime v.1.natAbs v.2.natAbs)
    (a b c d : Int) :
    0<P ∧ (∃ U, SignalCycle s a b c d U P) ∧
      ∀ U q : Nat, 0<q → SignalCycle s a b c d U q → P≤q ∧ P ∣ q := by
  obtain ⟨u,_,hc,_⟩ := event_schedule hh a b c d
  refine ⟨hp,⟨u,hc⟩,fun _ _ hq h => ?_⟩
  have hm := h.primitive hq hh hne hcop
  exact ⟨Nat.le_of_dvd hq hm,hm⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.axis_mass
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.odd_diagonal
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.even_mass
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.twice_divides
#print axioms LangtonsAnt.FinitePassage.Span.primitive_signal
