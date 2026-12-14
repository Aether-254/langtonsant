import RecordSignal

/-!
# Arithmetic of periods visible at the frontier

The start of a signal period may precede or follow the physical
translating regime. A common later window removes both prefixes.
-/
namespace LangtonsAnt.FinitePassage.Span

variable {s : State} {a b c d : Int} {U q T t P : Nat} {v : Point}

theorem SignalCycle.mass (h : SignalCycle s a b c d U q) (hq : 0<q)
    (hh : HighwayFrom s t P v) (ht : U≤T) :
    P*(events s a b c d T q).length=q*(v.1.natAbs+v.2.natAbs) := by
  obtain ⟨w,_,_,hc⟩ := event_schedule hh a b c d
  have hw := Nat.le_mul_of_pos_left w hq
  have he := hc (T+q*w) (by omega) q
  rw [h.events_shift ht,Nat.mul_comm P q,h.count ht] at he
  exact he

theorem SignalCycle.divisor (h : SignalCycle s a b c d U q) (hq : 0<q)
    (hh : HighwayFrom s t P v) (hp : 0<P) :
    P / Nat.gcd P (v.1.natAbs+v.2.natAbs) ∣ q := by
  let D := v.1.natAbs+v.2.natAbs
  have hg : 0<Nat.gcd P D := Nat.gcd_pos_of_pos_left _ hp
  have hm : P ∣ q*D := ⟨_,(h.mass hq hh (Nat.le_refl U)).symm⟩
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left P D),Nat.mul_comm,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) hm

private theorem quiet_append (s : State) (a b c d : Int) (T B M N : Nat) :
    quietCount s a b c d T B (M+N)=
      quietCount s a b c d T B M+quietCount s a b c d (T+M) B N := by
  induction N with
  | zero => simp [quietCount]
  | succ n ih =>
    rw [←Nat.add_assoc]
    simp only [quietCount,←Nat.add_assoc T M n]
    omega

theorem SignalCycle.quiet_shift (h : SignalCycle s a b c d U q) (ht : U≤T)
    (B N k : Nat) : quietCount s a b c d (T+q*k) B N=quietCount s a b c d T B N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [quietCount,quietCount,ih,Nat.add_right_comm T (q*k) n,h.events_shift (by omega)]

theorem SignalCycle.quiet_count (h : SignalCycle s a b c d U q) (ht : U≤T)
    (B k : Nat) : quietCount s a b c d T B (q*k)=k*quietCount s a b c d T B q := by
  induction k with
  | zero => simp [quietCount]
  | succ k ih => rw [Nat.mul_succ,quiet_append,h.quiet_shift ht,ih,Nat.succ_mul]

private theorem amplify {u v C : Nat} (h : ∀ k : Nat, k*u≤k*v+C) : u≤v := by
  by_cases hh : v+1≤u
  · have h₁ := Nat.mul_le_mul_left (C+1) hh
    rw [Nat.mul_add,Nat.mul_one] at h₁
    have h₂ := h (C+1)
    omega
  omega

/-- An additive allowance disappears on an exact signal period.
All q cyclic starting offsets count, including wraparound. -/
theorem SignalCycle.quiet_rate (h : SignalCycle s a b c d U q) (ht : U≤T)
    {B D C : Nat} (hb : ∀ N : Nat, N≤D*quietCount s a b c d T B N+C) :
    q≤D*quietCount s a b c d T B q := by
  apply amplify (C:=C)
  intro k
  have he := hb (q*k)
  rw [h.quiet_count ht,Nat.mul_left_comm D k,Nat.mul_comm q k] at he
  exact he

theorem SignalCycle.quiet_cover (h : SignalCycle s a b c d U q) (hq : 0<q)
    (ht : U≤T) (B : Nat) :
    q≤quietCount s a b c d T B q+B*(events s a b c d T q).length := by
  apply amplify (C:=B*(B*(events s a b c d T q).length))
  intro k
  have hu := Nat.le_mul_of_pos_left B hq
  have he := pause_cover s a b c d T B (q*k)
  have hs := events_subwindow s a b c d (Nat.le_refl T)
    (show T+(q*k+B-1)≤T+q*(k+B) by rw [Nat.mul_add];omega)
  rw [h.count ht,Nat.add_mul] at hs
  rw [h.quiet_count ht,Nat.mul_comm q k] at he
  rw [Nat.mul_comm q k] at hs
  have hm := Nat.mul_le_mul_left B hs
  rw [Nat.mul_add,Nat.mul_left_comm B k] at hm
  rw [Nat.mul_add]
  omega

theorem SignalCycle.twenty (h : SignalCycle s a b c d U q)
    (hl : InkRectangle s a b c d) (ht : U≤T) :
    q≤21*quietCount s a b c d T 20 q :=
  h.quiet_rate ht (C:=12680) (fun N => by have := quiet_twenty_count hl T N;omega)

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.mass
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.divisor
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.quiet_count
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.quiet_rate
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.quiet_cover
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.twenty
