import ClipGrowth
import MoatDensity

/-!
# Support costs for sets with locally missing projection levels

Every interval of eleven rows containing a retained point must omit a
level across its 43-column neighborhood. The omitted level can depend
on both the interval and the point. Any array of whole omitted rows
with gaps at most eleven suffices, without periodicity.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (trace rangeSize range_grows range_mono)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open AxialTen.Local (Close Near)
open AxialTen.Clip (Clean eleven)
open Bent (turnRegion rotated_trace exterior)

def Broken (S : Point → Prop) : Prop :=
  ∀ p, S p → ∀ B, B≤p.2 → p.2<B+11 →
    ∃ y, B≤y ∧ y<B+11 ∧
      ∀ q : Point, p.1-21≤q.1 → q.1≤p.1+21 → q.2=y → ¬S q

def Admissible (S : Point → Prop) : Prop :=
  ∃ d, Broken (turnRegion d S)

variable {S : Point → Prop} {s : State} {n r d : Nat}

theorem includes (h : Picket.Admissible S) : Admissible S := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,?_⟩
  intro p hp B hl hu
  obtain ⟨A,ha,hf⟩ := hd _ hp
  unfold AxialTen.Local.Inside at ha
  by_cases h : B<A
  · exact ⟨A-1,by omega,by omega,fun q h₁ h₂ h₃ => hf q h₁ h₂ (Or.inl h₃)⟩
  · exact ⟨A+10,by omega,by omega,fun q h₁ h₂ h₃ => hf q h₁ h₂ (Or.inr h₃)⟩

private theorem cover_trace (h : Broken S) (leaks seeds : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hi : ∀ i, i<n → s.board (trace s i)=true → trace s i∈seeds) :
    ∀ i, i<n → trace s i∈leaks.flatMap wall ++ (s.pos::seeds).flatMap seed := by
  intro i hit
  apply List.mem_append.mpr
  by_cases hs : S (trace s i)
  · by_cases h₀ : Close (trace s i) s.pos
    · exact Or.inr (List.mem_flatMap.mpr ⟨s.pos,by simp,seed_mem h₀⟩)
    by_cases hb : ∃ j, j<i ∧ Close (trace s i) (trace s j) ∧ s.board (trace s j)=true
    · obtain ⟨j,hj,hh,hc⟩ := hb
      exact Or.inr (List.mem_flatMap.mpr ⟨trace s j,List.mem_cons.mpr
        (Or.inr (hi _ (by omega) hc)),seed_mem hh⟩)
    have hc : Clean s i := by
      refine ⟨h₀,?_⟩
      intro j hj hclose
      cases hh : s.board (run s j).pos with
      | false => rfl
      | true => exact False.elim (hb ⟨j,hj,hclose,hh⟩)
    obtain ⟨B,hl,hu,hlev⟩ := eleven hc
    obtain ⟨y,h₁,h₂,h₃⟩ := h _ hs B hl hu
    obtain ⟨j,hj,hnear,hrow⟩ := hlev y h₁ h₂
    have hmiss := h₃ (trace s j) hnear.1 hnear.2.1 hrow
    have hne : (run s j).pos.2≠(run s i).pos.2 := by
      intro heq
      exact h₃ (trace s i) (by omega) (by omega) (heq.symm.trans hrow) hs
    exact Or.inl (List.mem_flatMap.mpr ⟨_,he j (by omega) hmiss,wall_mem hnear hne⟩)
  · exact Or.inl (List.mem_flatMap.mpr ⟨_,he i hit hs,List.mem_cons.mpr (Or.inl rfl)⟩)

/-- The two covers can overlap: initial ink anywhere on the queried
support is charged, including ink on the excluded walls. -/
theorem range_cover (h : Admissible S) (leaks seeds : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hi : ∀ i, i<n → s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ 861*leaks.length+817*(seeds.length+1) := by
  obtain ⟨d,hw⟩ := h
  have hh := cover_trace (s:=rotateState d s) (n:=n) hw
    (leaks.map (rotatePoint d)) (seeds.map (rotatePoint d)) (by
      intro i hit hp
      rw [rotated_trace] at hp ⊢
      simp only [turnRegion,rotatePoint_inverse] at hp
      exact List.mem_map.mpr ⟨trace s i,he i hit hp,rfl⟩)
    (by
      intro i hit hb
      rw [rotated_trace] at hb ⊢
      change s.board (rotatePoint (inverseRotation d) (rotatePoint d (trace s i)))=true at hb
      rw [rotatePoint_inverse] at hb
      exact List.mem_map.mpr ⟨trace s i,hi i hit hb,rfl⟩)
  let targets := (leaks.map (rotatePoint d)).flatMap wall ++
      ((rotateState d s).pos::seeds.map (rotatePoint d)).flatMap seed
  have hsub : seen (trace s) n ⊆ targets.map (rotatePoint (inverseRotation d)) := by
    intro p hp
    obtain ⟨i,hit,rfl⟩ := seen_mem.mp hp
    exact List.mem_map.mpr ⟨_,hh i hit,by rw [rotated_trace,rotatePoint_inverse]⟩
  have := (seen_nodup _ _).length_le_of_subset hsub
  simp only [targets,List.length_map,List.length_append,wall_len,seed_len,
    List.length_cons] at this
  exact this

open scoped Classical in
theorem local_bound (s : State) (n : Nat) (h : Admissible S) :
    rangeSize s n ≤ 861*(exterior S s n).length+817*((ink s n).length+1) := by
  apply range_cover h
  · intro i hit he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true he⟩
  · intro i hit hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,hb⟩

theorem robust_density (s : State) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S →
      r*rangeSize s n ≤ d*((exterior S s n).length+(ink s n).length) := by
  obtain ⟨N,hN⟩ := range_grows s (861*(r*817)+817)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  apply Nat.le_trans (local_bound s n h)
  rw [Nat.mul_add 861,Nat.mul_succ 817,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by decide : 817≤861)) _) _

theorem support_density (hf : FiniteSupport s.board) (hr : 861*r<d) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S → r*rangeSize s n ≤ d*(exterior S s n).length := by
  obtain ⟨seed,hs⟩ := hf
  let C := 817*(seed.length+1)
  obtain ⟨N,hN⟩ := range_grows s (861*(r*C)+C)
  refine ⟨N,?_⟩
  intro n hn S h
  apply absorb hr (Nat.le_trans hN (range_mono s hn))
  exact Nat.le_trans (local_bound s n h)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 817 (Nat.succ_le_succ (ink_le hs n))) _)

theorem divergence (hf : FiniteSupport s.board) (K : Nat) :
    ∃ N, ∀ n≥N, ∀ S, Admissible S → K<(exterior S s n).length := by
  obtain ⟨seed,hs⟩ := hf
  obtain ⟨N,hN⟩ := range_grows s (861*K+817*(seed.length+1)+1)
  refine ⟨N,?_⟩
  intro n hn S h
  have := Nat.le_trans hN (range_mono s hn)
  have := local_bound s n h
  have := ink_le hs n
  omega

end LangtonsAnt.Picket.Mesh
