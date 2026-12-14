import PeakWalls
import PeakStep

/-!
# Positive upper frequencies cannot miss an axial line

An arbitrary family of intervals can be fixed: all prefixes, all
intervals, or a chosen subfamily. Frequencies on the other lines
refer to **fixed** sites. The witnessing intervals need not be
the same on different lines.
-/
namespace LangtonsAnt.Occupation

def Frequent (F : Nat → Nat → Prop) (s : State) (p : Point) (L : Nat) : Prop :=
  ∀ N, ∃ T n, N ≤ n ∧ F T n ∧ n < L * count s T n p

def Vanishes (F : Nat → Nat → Prop) (s : State) (p : Point) : Prop :=
  ∀ L, ∃ N, ∀ T n, N ≤ n → F T n → L * count s T n p ≤ n

variable {F : Nat → Nat → Prop} {s : State} {p : Point} {L : Nat}

theorem Frequent.not_vanish (h : Frequent F s p L) : ¬ Vanishes F s p := by
  intro he
  obtain ⟨N,hN⟩ := he L
  obtain ⟨T,n,hn,hf,ht⟩ := h N
  exact Nat.not_le.mpr ht (hN T n hn hf)

theorem of_not_vanish (h : ¬ Vanishes F s p) : ∃ L, Frequent F s p L := by
  simp only [Vanishes,Classical.not_forall,not_exists,Nat.not_le] at h
  obtain ⟨L,hL⟩ := h
  refine ⟨L,?_⟩
  intro N
  obtain ⟨T,n,hn,hf,he⟩ := hL N
  exact ⟨T,n,hn,hf,he⟩

private theorem finite_choice (k : Nat) (P : Nat → Nat → Nat → Prop)
    (h : ∀ N, ∃ i < k, ∃ T n, N ≤ n ∧ P i T n) :
    ∃ i < k, ∀ N, ∃ T n, N ≤ n ∧ P i T n := by
  induction k with
  | zero =>
    obtain ⟨_,hh,_⟩ := h 0
    omega
  | succ k ih =>
    by_cases he : ∀ N, ∃ T n, N ≤ n ∧ P k T n
    · exact ⟨k,by omega,he⟩
    simp only [Classical.not_forall,not_exists,not_and] at he
    obtain ⟨U,hU⟩ := he
    obtain ⟨i,hi,hh⟩ := ih (by
      intro N
      obtain ⟨j,hj,T,n,hn,hp⟩ := h (U+N)
      refine ⟨j,?_,T,n,by omega,hp⟩
      have h₀ : j ≠ k := fun hu => hU T n (by omega) (hu ▸ hp)
      omega)
    exact ⟨i,by omega,hh⟩

theorem Frequent.north {x y : Int} (h : Frequent F s (x,y) L) :
    ∃ i < 2*L, Frequent F s (x+i,y+1) (32*(L*L)) := by
  unfold Frequent
  apply finite_choice (2*L) (fun i T n => F T n ∧ n < 32*(L*L)*count s T n (x+i,y+1))
  intro N
  obtain ⟨T,n,hn,hf,ht⟩ := h (N+48*(L*L))
  obtain ⟨i,hi,he⟩ := hot_step (s := run s T) (x := x) (y := y) (L := L) (n := n) ht (by omega)
  exact ⟨i,hi,T,n,by omega,hf,he⟩

theorem Frequent.rotate (h : Frequent F s p L) (r : Direction) :
    Frequent F (rotateState r s) (rotatePoint r p) L := by
  intro N
  obtain ⟨T,n,hn,hf,ht⟩ := h N
  refine ⟨T,n,hn,hf,?_⟩
  unfold count
  rw [rotate_run,rotated]
  exact ht

def cost (L : Nat) : Nat → Nat
  | 0 => L
  | d+1 => 32 * (cost L d * cost L d)

def reach (L : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => reach L d + 2*cost L d

private theorem walk (h : Frequent F s p L) (d : Nat) :
    ∃ q : Point, q.2 = p.2+d ∧ p.1 ≤ q.1 ∧ q.1 ≤ p.1+reach L d ∧ Frequent F s q (cost L d) := by
  induction d with
  | zero => exact ⟨p,by simp,Int.le_refl _,by simp [reach],h⟩
  | succ d ih =>
    obtain ⟨⟨x,y⟩,hy,hx,hz,ht⟩ := ih
    obtain ⟨i,hi,he⟩ := ht.north
    refine ⟨(x+i,y+1),?_,?_,?_,he⟩ <;>
      simp only [reach] at hy hx hz ⊢ <;> omega

theorem Frequent.side (h : Frequent F s p L) (r : Direction) (d : Nat) :
    ∃ q : Point, (rotatePoint r q).2 = (rotatePoint r p).2+d ∧
      (rotatePoint r p).1 ≤ (rotatePoint r q).1 ∧
      (rotatePoint r q).1 ≤ (rotatePoint r p).1+reach L d ∧
      Frequent F s q (cost L d) := by
  obtain ⟨z,hz,hx,hy,ht⟩ := walk (h.rotate r) d
  refine ⟨rotatePoint (inverseRotation r) z,?_,?_,?_,?_⟩
  · rwa [inverse_rotatePoint]
  · rwa [inverse_rotatePoint]
  · rwa [inverse_rotatePoint]
  · have hh := ht.rotate (inverseRotation r)
    rwa [rotateState_inverse] at hh

def line (b : Bool) (p : Point) : Int := if b then p.1 else p.2

theorem Frequent.line_witness (h : Frequent F s p L) (b : Bool) (Y : Int) :
    ∃ q : Point, line b q = Y ∧ Frequent F s q (cost L (Y-line b p).natAbs) := by
  let r : Direction := if b then (if p.1 ≤ Y then .west else .east)
    else (if p.2 ≤ Y then .north else .south)
  obtain ⟨q,he,_,_,hh⟩ := h.side r (Y-line b p).natAbs
  refine ⟨q,?_,hh⟩
  cases b
  · by_cases hu : p.2 ≤ Y <;> simp [line,r,hu,rotatePoint] at he ⊢ <;> omega
  · by_cases hu : p.1 ≤ Y <;> simp [line,r,hu,rotatePoint] at he ⊢ <;> omega

theorem vanish_of_line {b : Bool} {Y : Int}
    (h : ∀ q, line b q = Y → Vanishes F s q) (p : Point) : Vanishes F s p := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨L,hl⟩ := of_not_vanish hn
  obtain ⟨q,he,hq⟩ := hl.line_witness b Y
  exact hq.not_vanish (h q he)

theorem vanish_of_last (h : ∃ U, ∀ t ≥ U, (run s t).pos ≠ p) : Vanishes F s p := by
  obtain ⟨U,hU⟩ := h
  intro L
  refine ⟨L*U,fun T n hn _ => Nat.le_trans (Nat.mul_le_mul_left L ?_) hn⟩
  let ts := DiagonalStrip.visitTimes (run s T) p n
  have hh : ts ⊆ List.range U := by
    intro i hi
    have he := (DiagonalStrip.mem_visitTimes.mp hi).2
    rw [← run_add] at he
    exact List.mem_range.mpr (Nat.lt_of_not_ge fun hu => hU (T+i) (by omega) he)
  simpa only [count,List.length_range] using
    (DiagonalStrip.visitTimes_nodup (run s T) p n).length_le_of_subset hh

theorem transient_line {b : Bool} {Y : Int}
    (h : ∀ q, line b q = Y → ∃ U, ∀ t ≥ U, (run s t).pos ≠ q)
    (p : Point) (L : Nat) :
    ∃ N, ∀ T n, N ≤ n → L * count s T n p ≤ n := by
  obtain ⟨N,hN⟩ := vanish_of_line (F := fun _ _ => True)
    (b := b) (Y := Y) (s := s) (fun q hq => vanish_of_last (h q hq)) p L
  exact ⟨N,fun T n hn => hN T n hn trivial⟩

end LangtonsAnt.Occupation
