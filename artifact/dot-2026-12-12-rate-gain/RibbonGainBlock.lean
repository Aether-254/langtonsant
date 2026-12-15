import RibbonGainBelow

/-!
# Detecting uniform gain on one complete cycle

A periodic record signal with 104-compatible period can be
checked at its given onset. A single period must beat all zeroes
strictly at some phase, not merely on truncated windows.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {s : State} {a b c d : Int} {t p n U P : Nat}

theorem pulse_lag (hd : 104∣P) (p : Nat) : pulse (p+P)=pulse p := by
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  simp only [pulse,show (p+P)%104=p%104 by omega]

theorem rotate (hc : SignalCycle s a b c d U P) (hd : 104∣P) (m p : Nat) :
    errors s a b c d (U+m) (p+m) P=errors s a b c d U p P := by
  let f (i : Nat) := record s a b c d (U+i) != pulse (p+i)
  have hf (i : Nat) : f (i+P)=f i := by
    unfold f
    rw [←Nat.add_assoc,←Nat.add_assoc p i P,hc _ (by omega),pulse_lag hd]
  simpa only [count,errors,f,Nat.zero_add,Nat.add_assoc] using count_cycle f hf m

theorem whole (hd : 104∣P) (p : Nat) : 26*marks p P=P := by
  obtain ⟨k,rfl⟩ := hd
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,marks_add,Nat.mul_add,full,ih]

theorem no_gain (hc : SignalCycle s a b c d U P) (hp : 0<P) (hd : 104∣P)
    (hn : ∀ p, marks p P≤errors s a b c d U p P) (ht : U≤t) (p n : Nat) :
    marks p n≤errors s a b c d t p n+P := by
  induction n using Nat.strongRecOn generalizing t p with
  | ind n ih =>
    by_cases he : P≤n
    · let m := t-U
      let q := (p%104+104-m%104)%104
      have hm : U+m=t := by unfold m;omega
      have hq : (q+m)%104=p%104 := by unfold q;omega
      have hs : errors s a b c d (U+m) (q+m) P=errors s a b c d t p P := by
        rw [hm]
        unfold errors
        congr 1
        apply List.filter_congr
        intro i _
        simp only [pulse,show (q+m+i)%104=(p+i)%104 by omega]
      rw [rotate hc hd] at hs
      have h₁ := hn q
      have h₂ := whole hd q
      have h₃ := whole hd p
      have hh := ih (n-P) (by omega) (t:=t+P) (by omega) (p+P)
      rw [show n=P+(n-P) by omega,errors_add,marks_add]
      omega
    have hx : marks p n≤n := count_le pulse p n
    omega

theorem Uniform.block (h : Uniform s a b c d) (hc : SignalCycle s a b c d U P)
    (hp : 0<P) : ∃ p<104, errors s a b c d U p P<marks p P := by
  have hd := h.signal hc
  apply Classical.byContradiction
  intro hn
  have neg (p : Nat) : marks p P≤errors s a b c d U p P := by
    have he : errors s a b c d U p P=errors s a b c d U (p%104) P := by
      unfold errors
      congr 1
      apply List.filter_congr
      intro i _
      simp only [pulse,show (p+i)%104=(p%104+i)%104 by omega]
    have hh : marks (p%104) P≤errors s a b c d U (p%104) P :=
      Nat.le_of_not_lt (fun h₀ => hn ⟨p%104,by omega,h₀⟩)
    have hx := whole hd p
    have hy := whole hd (p%104)
    omega
  obtain ⟨K,_,hh⟩ := h
  obtain ⟨t,p,n,hl,he⟩ := hh (U+K*U+K*P+1)
  have hx := no_gain hc hp hd neg (t:=t+U) (by omega) (p+U) (n-U)
  have hm : marks p U≤U := count_le pulse p U
  have ha : marks p n≤errors s a b c d t p n+U+P := by
    rw [show n=U+(n-U) by omega,marks_add,errors_add]
    omega
  have hb := Nat.mul_le_mul_left K ha
  rw [Nat.mul_add,Nat.mul_add K] at hb
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.pulse_lag
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.rotate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.whole
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.no_gain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Uniform.block
