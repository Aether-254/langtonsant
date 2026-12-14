import MoatLocal
import BentDensity

/-!
# A finite support budget for separated channels

There can be arbitrarily many channels. They do not have to be globally
straight or share one choice of the excluded neighboring rows. For each
site only the two neighboring walls within 21 columns of it matter.
-/

namespace LangtonsAnt.Picket
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open AxialTen.Local (Inside Close Near payment core_close flank_near)
open Bent (turnRegion rotated_trace)

def Lanes (S : Point → Prop) : Prop :=
  ∀ p, S p → ∃ B, Inside B p ∧
    ∀ q : Point, p.1-21≤q.1 → q.1≤p.1+21 → (q.2=B-1 ∨ q.2=B+10) → ¬S q

def Admissible (S : Point → Prop) : Prop :=
  ∃ d, Lanes (turnRegion d S)

private def patch (q : Point) (Y : Int) (H : Nat) : List Point :=
  (List.range 43).flatMap fun x : Nat =>
    (List.range H).map fun y : Nat => (q.1-21+x,Y+y)

private def wall (q : Point) := q :: (patch q (q.2-10) 10 ++ patch q (q.2+1) 10)
private def seed (q : Point) := patch q (q.2-9) 19

private theorem patch_len (q : Point) (Y : Int) (H : Nat) :
    (patch q Y H).length=43*H := by
  simp only [patch,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]

private theorem wall_len (qs : List Point) : (qs.flatMap wall).length=861*qs.length := by
  have hh : ∀ q, (wall q).length=861 := by
    intro q
    rw [wall,List.length_cons,List.length_append,patch_len,patch_len]
  simp only [List.length_flatMap,hh,List.map_const',List.sum_replicate_nat,Nat.mul_comm qs.length]

private theorem seed_len (qs : List Point) : (qs.flatMap seed).length=817*qs.length := by
  have hh : ∀ q, (seed q).length=817 := by
    intro q
    rw [seed,patch_len]
  simp only [List.length_flatMap,hh,List.map_const',List.sum_replicate_nat,Nat.mul_comm qs.length]

private theorem patch_mem {p q : Point} {Y : Int} {H : Nat}
    (hl : q.1-21≤p.1) (hu : p.1≤q.1+21) (hy : Y≤p.2) (ht : p.2<Y+H) :
    p∈patch q Y H := by
  apply List.mem_flatMap.mpr
  refine ⟨(p.1-(q.1-21)).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨(p.2-Y).toNat,List.mem_range.mpr (by omega),
    by apply Prod.ext <;> dsimp only <;> omega⟩

private theorem wall_mem {p q : Point} (hn : Near p q) (he : q.2≠p.2) :
    p∈wall q := by
  unfold Near at hn
  apply List.mem_cons.mpr
  right
  apply List.mem_append.mpr
  by_cases h : p.2<q.2
  · exact Or.inl (patch_mem (by omega) (by omega) (by omega) (by omega))
  · exact Or.inr (patch_mem (by omega) (by omega) (by omega) (by omega))

private theorem seed_mem {p q : Point} (h : Close p q) : p∈seed q := by
  unfold Close at h
  exact patch_mem (by omega) (by omega) (by omega) (by omega)

variable {S : Point → Prop} {s : State} {n : Nat}

private theorem cover_trace (h : Lanes S) (leaks seeds : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hi : ∀ i, i<n → s.board (trace s i)=true → trace s i∈seeds) :
    ∀ i, i<n → trace s i∈leaks.flatMap wall ++ (s.pos::seeds).flatMap seed := by
  intro i hit
  apply List.mem_append.mpr
  by_cases hs : S (trace s i)
  · obtain ⟨B,hb,hflank⟩ := h _ hs
    change Inside B (run s i).pos at hb
    rcases payment rfl hb with h₀|⟨j,hj,hl,hu,hp⟩
    · exact Or.inr (List.mem_flatMap.mpr ⟨s.pos,by simp,seed_mem (core_close hb h₀)⟩)
    by_cases hw : (run s j).pos.2=B-1 ∨ (run s j).pos.2=B+10
    · have hh := flank_near hb hl hu hw
      have hh' := hflank (trace s j) hl hu hw
      exact Or.inl (List.mem_flatMap.mpr ⟨_,he j (by omega) hh',wall_mem hh.1 hh.2⟩)
    · have ht : Inside B (run s j).pos ∧ s.board (run s j).pos=true := by
        rcases hp with h'|h'|h'
        · exact False.elim (hw (Or.inl h'))
        · exact False.elim (hw (Or.inr h'))
        · exact h'
      exact Or.inr (List.mem_flatMap.mpr ⟨trace s j,List.mem_cons.mpr
        (Or.inr (hi _ (by omega) ht.2)),seed_mem (core_close hb ⟨hl,hu,ht.1⟩)⟩)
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

end LangtonsAnt.Picket
