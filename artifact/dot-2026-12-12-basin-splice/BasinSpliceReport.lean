import BasinSpliceReflection
import BasinSpliceOnset

/-!
# Sharp discovery and a doubled static signal

The first-visit signal has primitive eventual period L; the raw
static mark has primitive period 2L. The reflected, complemented
twin has the same two signals but opposite reads and a different
initially black discovery count. No support-finiteness hypothesis
is dropped from any finite-board inverse theorem.
-/
namespace LangtonsAnt.Basin.Splice
open Ripple Ripple.Fibre Spray

variable {m T Q P C : Nat} {s : State} {v : Point}

theorem Attains.reads (h : Attains s m P C v) :
    Ripple.Periodic (readColor s) T Q ↔ P∣Q := by
  rw [Ripple.Periodic,←highwayFrom_iff_reads]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨k,hk,_⟩ := h.motion_iff.mp hw
    exact ⟨k,hk⟩
  · rintro ⟨k,rfl⟩;exact ⟨_,h.displacement k T⟩

theorem static_clock (hm : 0<m) :
    Ripple.Periodic (signal (model m)) T Q ↔ 2*length m∣Q := by
  have h := family hm
  rw [Ripple.period_iff]
  constructor
  · rintro ⟨w,hw,hp⟩
    obtain ⟨k,rfl,rfl⟩ := h.motion_iff.mp hw
    have hh := hp.2
    simp only [drift,Int.sub_mul] at hh
    obtain ⟨q,hq⟩ : ∃ q,k=2*q := ⟨k/2,by omega⟩
    rw [hq,←Nat.mul_assoc,Nat.mul_comm (length m) 2]
    exact Nat.dvd_mul_right _ q
  · rintro ⟨k,rfl⟩
    rw [Nat.mul_assoc]
    exact Ripple.period_iff.mp (Ripple.twice (h.displacement k (T+1)))

theorem window (hm : 0<m) (n : Nat) :
    (volume (model m) (n+length m)=volume (model m) n+(2*m+2) ↔
      (if m=1 then 6 else 4)≤n) ∧
    (initiallyBlack (model m) (n+length m)=initiallyBlack (model m) n+stains m ↔
      (if m=1 then 6 else 0)≤n) := by
  by_cases h : m=1
  · subst m;exact Unit.passage n
  · have hl : 2≤m := by omega
    simp only [model,length,stains,h,ite_false,range_window hl,black_window hl]
    split <;> simp <;> omega

theorem ambiguity (hm : 0<m) :
    Attains (model m) m (length m) (stains m) (drift m) ∧
    Attains (negative (model m)) m (length m) (2*m+2-stains m) (mirror (drift m)) ∧
    stains m<2*m+2-stains m ∧
    ∀ n, (Fresh (negative (model m)) n ↔ Fresh (model m) n) ∧
      signal (negative (model m)) n=signal (model m) n ∧
      readColor (negative (model m)) n= !(readColor (model m) n) ∧
      initiallyBlack (negative (model m)) n+initiallyBlack (model m) n=volume (model m) n := by
  exact ⟨family hm,(family hm).reflect,by unfold stains;split <;> omega,
    fun n => ⟨reflected_fresh _ _,negative_signal _ _,negative_read _ _,exchange _ _⟩⟩

end LangtonsAnt.Basin.Splice
