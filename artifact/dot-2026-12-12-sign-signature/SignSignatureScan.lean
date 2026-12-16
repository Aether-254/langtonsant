import SignSignatureContact

/-!
# Earliest starts from bounded mismatches

For a proposed positive lag Q, compare two copies of the finite
ant Q steps apart. With N comparisons and a known onset no later
than N this computes that onset, not merely some valid start.
-/

namespace LangtonsAnt.SignTrace.Signature
open AffineCheck (bit)
open Onset (Clocks Primitive Stream)

abbrev Pair := FiniteState × FiniteState

def advancePair (x : Pair) : Pair := (x.1.step,x.2.step)

def pair (f : FiniteState) (Q i : Nat) : Pair := (f.run i,f.run (i+Q))

def mismatch (X : List Point) (i : Nat) (x : Pair) :=
  if bit X x.2=bit X x.1 then 0 else i+1

def lagScan (f : FiniteState) (X : List Point) (N Q : Nat) :=
  sweep advancePair (mismatch X) (f,f.run Q) 0 N 0

variable {f : FiniteState} {X : List Point} {c : Stream} {a p N Q : Nat}

theorem pair_step (f : FiniteState) (Q i : Nat) :
    advancePair (pair f Q i)=pair f Q (i+1) := by
  simp only [advancePair,pair,next,show i+Q+1=i+1+Q by omega]

theorem raw (f : FiniteState) (i : Nat) :
    bit [] (f.run i)=readColor f.toState i := by
  rw [readColor,←FiniteState.toState_run]
  simp [bit,FiniteState.toState]

theorem scan_le (hb : ∀ i, bit X (f.run i)=c i) (N Q B : Nat) :
    lagScan f X N Q≤B ↔ ∀ i, B≤i → i<N → c (i+Q)=c i := by
  have h := sweep_le (pair_step f Q) (mismatch X) 0 N 0 B
  simp only [Nat.zero_add,Nat.zero_le,true_and,forall_const,mismatch,pair,hb] at h
  refine h.trans ?_
  constructor
  · intro hh i hi hj
    have := hh i hj
    split at this
    · assumption
    omega
  intro hh i hi
  split
  · exact Nat.zero_le _
  rename_i he
  exact Nat.lt_of_not_le (fun h' => he (hh i h' hi))

theorem scan_eq (hb : ∀ i, bit X (f.run i)=c i) (hc : Primitive c a p)
    (ha : a≤N) (hq : 0<Q) (hd : p∣Q) : lagScan f X N Q=a := by
  have hs : Repeats c a Q := (hc.law _ _).mpr (Or.inr ⟨Nat.le_refl _,hd⟩)
  apply Nat.le_antisymm
  · exact (scan_le hb N Q a).mpr (fun i hi _ => hs i hi)
  have hh := (scan_le hb N Q _).mp (Nat.le_refl _)
  apply (Onset.least hc _ hq).1
  intro i hi
  by_cases he : i<N
  · exact hh i hi he
  exact hs i (by omega)

end LangtonsAnt.SignTrace.Signature
