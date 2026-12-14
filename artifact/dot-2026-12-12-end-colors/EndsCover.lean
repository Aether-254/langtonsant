import EndsLocal

/-!
# Supports controlled by joint color defects

A guard set need only eliminate the *simultaneous* two-color witness
on both sides of one center. It may be chosen after viewing the run.
Neither entire endpoint board is required to have finite support.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open AxialTen.Local (Near Close)
open AxialTen.Clip (Projects Before After four_colors)
open Bent (turnRegion rotated_trace exterior)

variable {S : Point → Prop} {s : State} {n i : Nat} {G : List Point}

def Uncovered (s : State) (n i : Nat) (G : List Point) : Prop :=
  (∀ b : Bool, ∃ j, j<i ∧ Close (trace s i) (trace s j) ∧
    s.board (trace s j)=b ∧ trace s j∉G) ∧
  (∀ c : Bool, ∃ k, i<k ∧ k<n ∧ Close (trace s i) (trace s k) ∧
    (run s n).board (trace s k)=c ∧ trace s k∉G)

def Guards (s : State) (n : Nat) (G : List Point) : Prop :=
  ∀ d i, i<n → ¬ Uncovered (rotateState d s) n i (G.map (rotatePoint d))

theorem blind (h : Broken S) (hs : S (trace s i))
    (hh : ∀ j, j<n → Near (trace s i) (trace s j) →
      (trace s j).2≠(trace s i).2 → S (trace s j)) :
    ¬Projects s n (trace s i) := by
  rintro ⟨Y,hl,hu,hp⟩
  obtain ⟨y,hl',hu',hmiss⟩ := h _ hs Y hl hu
  obtain ⟨j,hj,hnear,hy⟩ := hp y hl' hu'
  have hn : (trace s j).2≠(trace s i).2 := by
    intro he
    exact hmiss (trace s i) (by omega) (by omega) (he.symm.trans hy) hs
  exact hmiss _ hnear.1 hnear.2.1 hy (hh _ hj hnear hn)

private theorem cover_trace (h : Broken S) (leaks : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hg : ∀ i, i<n → ¬Uncovered s n i G) :
    ∀ i, i<n → trace s i∈leaks.flatMap wall ++ (s.pos::trace s (n-1)::G).flatMap seed := by
  intro i hi
  apply List.mem_append.mpr
  by_cases hn : trace s i∈leaks.flatMap wall
  · exact Or.inl hn
  right
  apply Classical.byContradiction
  intro hbad
  have hmiss (q : Point) (hq : Close (trace s i) q) : q∉s.pos::trace s (n-1)::G :=
    fun hm => hbad (List.mem_flatMap.mpr ⟨q,hm,seed_mem hq⟩)
  have hd (j : Nat) (hj : Close (trace s i) (trace s j)) : trace s j∉G :=
    fun hm => hmiss _ hj (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm))))
  have h₀ : ¬Close (trace s i) s.pos := fun h => hmiss _ h (by simp)
  have h₁ : ¬Close (trace s i) (trace s (n-1)) := fun h => hmiss _ h (by simp)
  have hs : S (trace s i) := by
    apply Classical.byContradiction
    intro h
    exact hn (List.mem_flatMap.mpr ⟨_,he _ hi h,List.mem_cons.mpr (Or.inl rfl)⟩)
  have hp := blind (n:=n) h hs (by
    intro j hj hh hy
    apply Classical.byContradiction
    intro hh'
    exact hn (List.mem_flatMap.mpr ⟨_,he _ hj hh',wall_mem hh hy⟩))
  obtain ⟨before,after⟩ := four_colors hi h₀ h₁ hp
  apply hg i hi
  constructor
  · intro b
    obtain ⟨j,hj,hh,hb⟩ := before b
    exact ⟨j,hj,hh,hb,hd j hh⟩
  · intro c
    obtain ⟨k,hk,hk',hh,hc⟩ := after c
    exact ⟨k,hk,hk',hh,hc,hd k hh⟩

theorem guarded_cover (h : Admissible S) (leaks : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks) (hg : Guards s n G) :
    rangeSize s n ≤ 861*leaks.length+817*(G.length+2) := by
  obtain ⟨d,hw⟩ := h
  have hh := cover_trace (s:=rotateState d s) (n:=n) hw
    (leaks.map (rotatePoint d)) (by
      intro i hit hp
      rw [rotated_trace] at hp ⊢
      simp only [turnRegion,rotatePoint_inverse] at hp
      exact List.mem_map.mpr ⟨trace s i,he i hit hp,rfl⟩) (hg d)
  let targets := (leaks.map (rotatePoint d)).flatMap wall ++
      ((rotateState d s).pos::trace (rotateState d s) (n-1)::G.map (rotatePoint d)).flatMap seed
  have hsub : seen (trace s) n ⊆ targets.map (rotatePoint (inverseRotation d)) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := seen_mem.mp hp
    exact List.mem_map.mpr ⟨_,hh j hj,by rw [rotated_trace,rotatePoint_inverse]⟩
  have := (seen_nodup _ _).length_le_of_subset hsub
  simp only [targets,List.length_map,List.length_append,wall_len,seed_len,
    List.length_cons] at this
  exact this

open scoped Classical in
theorem guarded_range (h : Admissible S) (hg : Guards s n G) :
    rangeSize s n ≤ 861*(exterior S s n).length+817*(G.length+2) := by
  apply guarded_cover h _ _ hg
  intro i hi he
  exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hi,rfl⟩,decide_eq_true he⟩

end LangtonsAnt.Picket.Mesh
