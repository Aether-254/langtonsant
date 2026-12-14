import BentCover

/-!
# Rotation and uniform exterior density for regions chosen after the prefix
-/

namespace LangtonsAnt.Bent
open Mouth.Pocket.Ten (trace rangeSize range_grows range_mono)
open Mouth.Pocket.Ten.Track (seen seen_nodup seen_mem)

variable {R W n : Nat} {S : Point → Prop} {s : State}

def turnRegion (d : Direction) (S : Point → Prop) (q : Point) : Prop :=
  S (rotatePoint (inverseRotation d) q)

/-- A rotation by any number of quarter-turns is allowed. -/
def Admissible (R W : Nat) (S : Point → Prop) : Prop :=
  ∃ d, Windows R (turnRegion d S) ∧ Seats W (turnRegion d S)

theorem rotated_trace (d : Direction) (s : State) (i : Nat) :
    trace (rotateState d s) i=rotatePoint d (trace s i) := by
  unfold trace
  rw [rotate_run]
  rfl

private theorem rotated_size (d : Direction) (s : State) (n : Nat) :
    rangeSize s n ≤ rangeSize (rotateState d s) n := by
  have hsub : seen (trace s) n ⊆
      (seen (trace (rotateState d s)) n).map (rotatePoint (inverseRotation d)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
    exact List.mem_map.mpr ⟨_,seen_mem.mpr ⟨i,hi,rfl⟩,by
      rw [rotated_trace,rotatePoint_inverse]⟩
  have := (seen_nodup _ _).length_le_of_subset hsub
  rw [List.length_map] at this
  exact this

theorem rotated_cover (h : Admissible R W S) (leaks seeds : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hi : ∀ i, i<n → S (trace s i) → s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ W*R*(leaks.length+seeds.length+2)+W+leaks.length := by
  obtain ⟨d,hw,hc⟩ := h
  have hh := range_cover (s:=rotateState d s) (n:=n) hw hc
    (leaks.map (rotatePoint d)) (seeds.map (rotatePoint d)) (by
      intro i hit hp
      rw [rotated_trace] at hp ⊢
      simp only [turnRegion,rotatePoint_inverse] at hp
      exact List.mem_map.mpr ⟨trace s i,he i hit hp,rfl⟩)
    (by
      intro i hit hp hb
      rw [rotated_trace] at hp hb ⊢
      simp only [turnRegion,rotatePoint_inverse] at hp
      change s.board (rotatePoint (inverseRotation d) (rotatePoint d (trace s i)))=true at hb
      rw [rotatePoint_inverse] at hb
      exact List.mem_map.mpr ⟨trace s i,hi i hit hp hb,rfl⟩)
  rw [List.length_map,List.length_map] at hh
  exact Nat.le_trans (rotated_size d s n) hh

open scoped Classical in
theorem adaptive_bound (s : State) (n : Nat) (h : Admissible R W S) :
    rangeSize s n ≤ W*R*((exterior S s n).length+(ink S s n).length+2)+W+
      (exterior S s n).length := by
  apply rotated_cover h
  · intro i hit he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true he⟩
  · intro i hit hv hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true ⟨hv,hb⟩⟩

private theorem absorb {T K r d C P : Nat} (hr : (P+1)*r<d)
    (ht : (P+1)*(r*C)+C≤T) (hb : T≤(P+1)*K+C) : r*T≤d*K := by
  have h₀ : r*C≤K := by
    apply Nat.le_of_not_gt
    intro he
    have := Nat.mul_lt_mul_of_pos_left he (show 0<P+1 by omega)
    omega
  calc
    _ ≤ r*((P+1)*K+C) := Nat.mul_le_mul_left _ hb
    _ = (P+1)*r*K+r*C := by rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm r (P+1)]
    _ ≤ (P+1)*r*K+K := Nat.add_le_add_left h₀ _
    _ = ((P+1)*r+1)*K := by rw [Nat.succ_mul ((P+1)*r)]
    _ ≤ _ := Nat.mul_le_mul_right _ hr

theorem robust_density (s : State) {r d : Nat} (hr : (W*R+1)*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible R W S →
      r*rangeSize s n ≤ d*((exterior S s n).length+(ink S s n).length) := by
  let C := W*R*2+W
  obtain ⟨N,hN⟩ := range_grows s ((W*R+1)*(r*C)+C)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  have hh := adaptive_bound s n h
  rw [Nat.mul_add _ _ 2] at hh
  rw [Nat.succ_mul]
  unfold C
  omega

theorem support_density (hf : FiniteSupport s.board) {r d : Nat} (hr : (W*R+1)*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible R W S → r*rangeSize s n ≤ d*(exterior S s n).length := by
  obtain ⟨seed,hs⟩ := hf
  let C := W*R*(seed.length+2)+W
  obtain ⟨N,hN⟩ := range_grows s ((W*R+1)*(r*C)+C)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  have hh := adaptive_bound s n h
  have hm := Nat.mul_le_mul_left (W*R) (Nat.add_le_add_right (ink_le hs S n) 2)
  rw [Nat.add_assoc (exterior S s n).length,Nat.mul_add] at hh
  rw [Nat.succ_mul]
  unfold C
  omega

end LangtonsAnt.Bent
