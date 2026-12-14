import RecordPhase

/-!
# A decoder for the standard phase from 46 consecutive record bits
-/
namespace LangtonsAnt.FinitePassage.Span.Sync

def pack : List Bool → Nat
  | [] => 0
  | b::xs => b.toNat ||| (pack xs <<< 1)

def decode (xs : List Bool) : Nat := phase (pack (xs.take 46))

private theorem high_bit (b : Bool) (i : Nat) : b.toNat.testBit (i+1)=false := by
  cases b with
  | false => exact Nat.zero_testBit _
  | true =>
    change (2^0 : Nat).testBit (i+1)=false
    rw [Nat.testBit_two_pow,decide_eq_false (by omega)]

theorem pack_test (xs : List Bool) (i : Nat) :
    (pack xs).testBit i=xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => exact Nat.zero_testBit _
  | cons b xs ih =>
    rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      rw [high_bit,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,
        Bool.false_or,List.getElem?_cons_succ,ih]

variable {s : State} {a b c d : Int} {T N t n : Nat} {v : Point}

theorem pack_key (ht : T≤t)
    (hm : ∀ j≥t, record s a b c d j=true ↔ standardPulse (j-T))
    (hn : 46≤n) : pack ((factor s a b c d t n).take 46)=key ((t-T)%104) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_test]
  by_cases hi : i<46
  · apply Bool.eq_iff_iff.mpr
    rw [List.getElem?_take_of_lt hi,factor,List.getElem?_map,
      List.getElem?_range (by omega),Option.map_some,Option.getD_some,hm _ (by omega),
      key_test (Nat.mod_lt _ (by decide)) hi]
    rw [show t+i-T=t-T+i by omega]
    simp only [standardPulse,Nat.mod_add_mod]
  rw [List.getElem?_eq_none (by rw [List.length_take];omega),key,Nat.testBit_mod_two_pow,
    decide_eq_false hi,Bool.false_and]
  rfl

theorem reconstruct (h : StandardHighwayFrom s T v) (a b c d : Int) :
    ∃ N≥T, ∀ t≥N, ∀ n≥46, decode (factor s a b c d t n)=(t-T)%104 := by
  obtain ⟨N,hN,hm⟩ := standard_phase h a b c d
  exact ⟨N,hN,fun _ ht _ hn => by
    rw [decode,pack_key (Nat.le_trans hN ht) (fun _ hj => hm _ (Nat.le_trans ht hj)) hn,
      phase_key (Nat.mod_lt _ (by decide))]⟩

theorem ambiguous_late (h : StandardHighwayFrom s T v) (a b c d : Int)
    (hn : n<46) (U : Nat) :
    ∃ t≥U, (t-T)%104=48 ∧ (t+1-T)%104=49 ∧
      factor s a b c d t n=factor s a b c d (t+1) n := by
  obtain ⟨N,hN,hm⟩ := standard_phase h a b c d
  let t := T+104*(N+U)+48
  refine ⟨t,by dsimp [t];omega,by dsimp [t];omega,by dsimp [t];omega,factor_eq.mpr ?_⟩
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [hm _ (by dsimp [t];omega),hm _ (by dsimp [t];omega)]
  have ha := ambiguous i (by omega)
  unfold standardPulse at *
  dsimp [t]
  omega

theorem sharp (h : StandardHighwayFrom s T v) (a b c d : Int) (n : Nat) :
    (∃ f : List Bool → Nat, ∃ U, ∀ t≥U, f (factor s a b c d t n)=(t-T)%104) ↔ 46≤n := by
  constructor
  · rintro ⟨f,U,hf⟩
    apply Nat.le_of_not_lt
    intro hn
    obtain ⟨t,ht,h₁,h₂,he⟩ := ambiguous_late h a b c d hn U
    have hf' := congrArg f he
    rw [hf _ ht,hf _ (by omega),h₁,h₂] at hf'
    contradiction
  intro hn
  obtain ⟨N,_,hf⟩ := reconstruct h a b c d
  exact ⟨decode,N,fun t ht => hf t ht n hn⟩

end LangtonsAnt.FinitePassage.Span.Sync

#print axioms LangtonsAnt.FinitePassage.Span.Sync.pack_key
#print axioms LangtonsAnt.FinitePassage.Span.Sync.reconstruct
#print axioms LangtonsAnt.FinitePassage.Span.Sync.ambiguous_late
#print axioms LangtonsAnt.FinitePassage.Span.Sync.sharp
