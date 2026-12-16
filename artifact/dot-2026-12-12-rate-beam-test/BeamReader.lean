import BeamExact

/-!
# A total Boolean test for a specified record period from a specified time
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def balanced (v : View) (T q d i j : Nat) : Bool :=
  let U := first T d q i
  let P := span q i j
  count v (U+P) P == mileage (vector v.s U P)

def checks (v : View) (T q : Nat) : Bool :=
  (List.range (high T q)).all (fun n => decide (T≤n → lamp v (n+q)=lamp v n)) &&
  (List.range q).any fun d => lamp v (T+d) &&
    (List.range (budget q+1)).any fun j => (List.range j).any fun i =>
      name v (T+d) q i == name v (T+d) q j && balanced v T q d i j

/-- Includes q=0 by the reflexive convention of SignalCycle. -/
def detects (v : View) (T q : Nat) : Bool :=
  q==0 || checks v T q

variable {v : View} {T q d i j : Nat}

theorem balanced_iff : balanced v T q d i j=true ↔ Balanced v T q d i j := by
  unfold Balanced balanced
  exact beq_iff_eq

theorem checks_iff : checks v T q=true ↔ Certified v T q := by
  simp only [checks,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq,beq_iff_eq,balanced_iff]
  constructor
  · rintro ⟨hf,d,hd,hm,j,hj,i,hi,he,hb⟩
    exact ⟨fun n ht hn => hf n hn ht,d,hd,hm,i,j,hi,by omega,he,hb⟩
  rintro ⟨hf,d,hd,hm,i,j,hi,hj,he,hb⟩
  exact ⟨fun n hn ht => hf n ht hn,d,hd,hm,j,by omega,i,hi,he,hb⟩

theorem detects_iff (hl : v.Legit) :
    detects v T q=true ↔ SignalCycle v.s v.a v.b v.c v.d T q := by
  by_cases hz : q=0
  · subst q
    exact ⟨fun _ _ _ => rfl,fun _ => by simp [detects]⟩
  rw [detects,Bool.or_eq_true,beq_iff_eq,or_iff_right hz,checks_iff,exact_cycle hl (by omega)]

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.balanced_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.checks_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.detects_iff
