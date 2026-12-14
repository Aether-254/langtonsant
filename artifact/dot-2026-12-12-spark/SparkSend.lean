import SparkCapacity

/-!
# Balanced payments at the two faces

An uncovered face sends one unit. When an exposed four forces
five departures from its neighbor it receives a second unit.
A six can afford this double payment because then its far face
is covered; a seven or higher can afford it on both sides.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Light (neighbor Row FourLabel)
variable {P : Nat} {r : Nat → Bool} {t : Int} {b : Bool}

noncomputable def send (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) : Nat := by
  classical
  exact if FourLabel P r t b then 0 else
    if 6 ≤ visits P r t ∧ 5 ≤ traffic P r t (beta r) b then 2 else 1

theorem at_most (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    send P r t b ≤ 2 := by
  unfold send
  repeat' first | split | decide

theorem covered (hf : FourLabel P r t b) : send P r t b = 0 := by
  simp [send,hf]

theorem uncovered (hf : ¬FourLabel P r t b) : 1 ≤ send P r t b := by
  rw [send,ite_eq_right hf]
  split <;> decide

theorem none_iff (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    send P r t b = 0 ↔ FourLabel P r t b := by
  constructor
  · intro he
    by_cases hf : FourLabel P r t b
    · exact hf
    · have := uncovered hf
      omega
  · exact covered

theorem five_or_less (hv : visits P r t ≤ 5) (b : Bool) :
    send P r t b ≤ 1 := by
  have hn : ¬6 ≤ visits P r t := by omega
  simp only [send,hn,false_and,↓reduceIte]
  split <;> decide

theorem paid (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r)
    (hc : 5 ≤ traffic P r t (beta r) b) : send P r t b = 2 := by
  have nf : ¬FourLabel P r t b := fun hf => by have := capacity hf;omega
  obtain ⟨i,hi,_,bi⟩ := through h hz hl hu (!b)
  have he : 0 < traffic P r t (beta r) (!b) :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,by simp [bi]⟩)
  have := total P r t (beta r) b
  simp [send,nf,hc,show 6 ≤ visits P r t by omega]

theorem heavy (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hl : botLayer P r < t) (hu : t < topLayer P r) (ho : t%2=1)
    (hv : 6 ≤ visits P r t) :
    10 + send P r t true + send P r t false ≤ 2*visits P r t := by
  have h₁ := at_most P r t true
  have h₂ := at_most P r t false
  by_cases h₆ : visits P r t ≤ 6
  · by_cases ha : 5 ≤ traffic P r t (beta r) true
    · have := covered (all_but_one h hz hl hu ho h₆ ha)
      simp only [Bool.not_true] at this
      omega
    by_cases hb : 5 ≤ traffic P r t (beta r) false
    · have := covered (all_but_one h hz hl hu ho h₆ hb)
      simp only [Bool.not_false] at this
      omega
    simp only [send,ha,hb,and_false,↓reduceIte]
    split <;> split <;> omega
  · omega

end LangtonsAnt.OddTransit.Spark
