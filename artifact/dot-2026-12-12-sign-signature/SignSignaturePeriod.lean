import SignSignatureScan

/-!
# The primitive physical lag

A supplied translating suffix bounds the search. Only positive
divisors q of P need to be tried, and comparing P read pairs
at lag q suffices because the entire suffix already repeats at P.
-/

namespace LangtonsAnt.SignTrace.Signature
open Onset (Clocks Stream)

def leastFrom (ok : Nat → Bool) : Nat → Nat → Nat
  | i,0 => i
  | i,n+1 => if ok i then i else leastFrom ok (i+1) n

theorem leastFrom_eq {ok : Nat → Bool} {p : Nat} (hit : ok p=true)
    (first : ∀ i, i<p → ok i≠true) (i n : Nat) (lo : i≤p) (hi : p≤i+n) :
    leastFrom ok i n=p := by
  induction n generalizing i with
  | zero => rw [leastFrom];omega
  | succ n ih =>
    rw [leastFrom]
    by_cases he : i=p
    · rw [he,ite_eq_left hit]
    rw [ite_eq_right (first i (by omega))]
    exact ih _ (by omega) (by omega)

variable {c : Stream} {U P Q u a L p : Nat} {f : FiniteState} {w v : Point}

theorem periodic_check (hs : Repeats c U P) (hp : 0<P) :
    (∀ i, i<P → c (U+(i+Q))=c (U+i)) ↔ Repeats c U Q := by
  constructor
  · intro hh j hj
    obtain ⟨r,rfl⟩ := Nat.le.dest hj
    have he (i : Nat) : c (U+i+r/P*P)=c (U+i) :=
      multiples hs (Nat.le_add_right U i) (r/P)
    have hd : r%P+r/P*P=r := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div r P
    rw [show U+r+Q=U+(r%P+Q)+r/P*P by omega,he,hh _ (Nat.mod_lt _ hp),
      ← he (r%P),show U+r%P+r/P*P=U+r by omega]
  intro hh i _
  rw [←Nat.add_assoc]
  exact hh (U+i) (by omega)

def accepts (g : FiniteState) (P q : Nat) : Bool :=
  decide (0<q ∧ q∣P) && decide (lagScan g [] P q=0)

def period (f : FiniteState) (U P : Nat) : Nat :=
  leastFrom (accepts (f.run U) P) 1 (P-1)

theorem at_start (f : FiniteState) (U i : Nat) :
    AffineCheck.bit [] ((f.run U).run i)=readColor f.toState (U+i) := by
  rw [raw,FiniteState.toState_run,readColor,readColor,run_add]

theorem accepts_iff (h : HighwayFrom f.toState U P w) (hp : 0<P) :
    accepts (f.run U) P Q=true ↔ 0<Q ∧ Q∣P ∧ Repeats (readColor f.toState) U Q := by
  have hs : Repeats (readColor f.toState) U P := fun _ hi => h.reads_periodic hi
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,←Nat.le_zero,
    scan_le (at_start f U),and_assoc]
  simp only [Nat.zero_le,forall_const]
  exact and_congr_right fun _ => and_congr_right fun _ => periodic_check hs hp

theorem parameters (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (hc : Clocks f.toState f.toState.board u a L p v) :
    u≤U ∧ p∣P ∧ p≤P := by
  have hd : p∣P := by obtain ⟨k,hk,_⟩ := hc.motion.div h;exact ⟨k,hk⟩
  exact ⟨hc.motion.entry _ _ _ hp h,hd,Nat.le_of_dvd hp hd⟩

theorem period_eq (h : HighwayFrom f.toState U P w) (hp : 0<P)
    (hc : Clocks f.toState f.toState.board u a L p v) :
    period f U P=p := by
  obtain ⟨hu,hd,hl⟩ := parameters h hp hc
  have hp' := hc.motion.pos
  apply leastFrom_eq _ _ _ _ hp' (by omega)
  · exact (accepts_iff h hp).mpr ⟨hp',hd,fun i hi =>
      Onset.base (Onset.physical hc.motion) i (by omega)⟩
  intro i hi he
  obtain ⟨hi',_,hs⟩ := (accepts_iff h hp).mp he
  exact Nat.not_le_of_gt hi (Nat.le_of_dvd hi'
    (Onset.least (Onset.physical hc.motion) hs hi').2)

end LangtonsAnt.SignTrace.Signature
