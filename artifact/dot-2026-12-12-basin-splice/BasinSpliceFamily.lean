import BasinSpliceSingle

/-!
# Simultaneous sharpness for every positive displacement size

The least first-discovery period and the least positive translating
period coincide in this family. These are infinite-support models.
-/
namespace LangtonsAnt.Basin.Splice
open Ripple.Fibre Spray

def model (m : Nat) := if m=1 then Unit.seed else seed m

def length (m : Nat) := if m=1 then 10 else period m

def stains (m : Nat) := if m=1 then 1 else m-1

structure Attains (s : State) (m P C : Nat) (v : Point) : Prop where
  size : peak v=m
  late : 2*m<P
  motion : HighwayFrom s 0 P v
  infinite : ¬FiniteSupport s.board
  discovery : Grows (volume s) P (2*m+2)
  pigment : Grows (initiallyBlack s) P C
  primitive : ∀ {Q}, Beat s Q ↔ P∣Q
  minimal : Ford.Minimal s P
  halves : ∀ T, Gap.half s T P 0=m+1 ∧ Gap.half s T P 1=m+1

variable {m P Q C K T : Nat} {s : State} {v : Point}

theorem family (hm : 0<m) : Attains (model m) m (length m) (stains m) (drift m) := by
  by_cases h : m=1
  · subst m
    exact ⟨rfl,by decide,Unit.moves,Unit.infinite,Unit.gain,Unit.pigment,
      Unit.primitive,Unit.minimal,Unit.halves⟩
  · have hh : 2≤m := by omega
    simp only [length,model,stains,h,ite_false]
    exact ⟨size hh,by unfold period;omega,moves hh,infinite hh,gain hh,pigment hh,
      primitive hh,minimal hh,halves hh⟩

theorem Attains.range (h : Attains s m P C v) :
    Grows (volume s) Q K ↔ ∃ k,Q=P*k ∧ K=(2*m+2)*k := by
  constructor
  · intro hg
    obtain ⟨k,rfl⟩ := h.primitive.mp hg.beat
    obtain ⟨N,hN⟩ := hg
    obtain ⟨A,hA⟩ := h.discovery.multiply k
    exact ⟨k,rfl,Nat.add_left_cancel ((hN (N+A) (by omega)).symm.trans (hA _ (by omega)))⟩
  · rintro ⟨k,rfl,rfl⟩;exact h.discovery.multiply k

theorem Attains.displacement (h : Attains s m P C v) (k T : Nat) :
    HighwayFrom s T (P*k) (v.1*k,v.2*k) := by
  intro n _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,(h.motion _ (Nat.zero_le _)).1,
      (h.motion _ (Nat.zero_le _)).2,ih.1,ih.2]
    refine ⟨Prod.ext ?_ ?_,rfl⟩ <;>
      simp only [Int.natCast_succ,Int.mul_add,Int.mul_one] <;> omega

theorem Attains.motion_iff (h : Attains s m P C v) {w : Point} :
    HighwayFrom s T Q w ↔ ∃ k, Q=P*k ∧ w=(v.1*k,v.2*k) := by
  constructor
  · intro hh
    have hd : P∣Q := by
      by_cases hq : Q=0
      · rw [hq];exact Nat.dvd_zero _
      · exact h.primitive.mp ((occupied hh (by omega)).mpr rfl).beat
    obtain ⟨k,rfl⟩ := hd
    have he := (hh T (Nat.le_refl _)).1.symm.trans ((h.displacement k T) T (Nat.le_refl _)).1
    simp only [Prod.mk.injEq] at he
    exact ⟨k,rfl,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩
  · rintro ⟨k,rfl,rfl⟩;exact h.displacement k T

end LangtonsAnt.Basin.Splice
