import EndsCover

/-!
# Packing independent two-end color witnesses

Take any maximal packing of mixed centers with disjoint 43 by 19 boxes.
It works for every region in the same orientation, without any choices
depending on that region. Each packed box certifies all four colors.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)
open AxialTen.Local (Near Close)
open AxialTen.Clip (Before After four_colors)
open Bent (exterior)

variable {s : State} {n : Nat} {p q : Point}

def Mixed (s : State) (n : Nat) (p : Point) : Prop :=
  ∃ i, i<n ∧ trace s i=p ∧ Before s i ∧ After s n i

def Wide (p q : Point) : Prop :=
  q.1-42≤p.1 ∧ p.1≤q.1+42 ∧ q.2-18≤p.2 ∧ p.2≤q.2+18

def Packed (s : State) (n : Nat) (L : List Point) : Prop :=
  (∀ p, p∈L → Mixed s n p) ∧ L.Pairwise (fun p q => ¬Wide p q)

theorem Packed.disjoint {L : List Point} (h : Packed s n L) :
    L.Pairwise (fun p q => ∀ z, Close p z → ¬Close q z) := by
  apply h.2.imp
  intro p q he z h₁ h₂
  unfold Wide at he
  unfold Close at h₁ h₂
  omega

theorem Packed.nodup {L : List Point} (h : Packed s n L) : L.Nodup := by
  apply h.2.imp
  rintro p _ hn rfl
  exact hn (by unfold Wide;omega)

private theorem select (s : State) (n : Nat) (xs : List Point) :
    ∃ L, Packed s n L ∧ ∀ p, p∈xs → Mixed s n p → ∃ q, q∈L ∧ Wide p q := by
  induction xs with
  | nil => exact ⟨[],⟨by simp,.nil⟩,by simp⟩
  | cons p xs ih =>
    obtain ⟨L,hL,hcover⟩ := ih
    by_cases h : Mixed s n p ∧ ¬∃ q, q∈L ∧ Wide p q
    · refine ⟨p::L,⟨?_,.cons ?_ hL.2⟩,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|hm
        · exact h.1
        · exact hL.1 q hm
      · exact fun q hq he => h.2 ⟨q,hq,he⟩
      · intro q hq hm
        rcases List.mem_cons.mp hq with rfl|hs
        · exact ⟨q,by simp,by unfold Wide;omega⟩
        · obtain ⟨r,hr,hw⟩ := hcover q hs hm
          exact ⟨r,List.mem_cons.mpr (Or.inr hr),hw⟩
    · refine ⟨L,hL,?_⟩
      intro q hq hm
      rcases List.mem_cons.mp hq with rfl|hs
      · exact Classical.byContradiction (fun hn => h ⟨hm,hn⟩)
      · exact hcover q hs hm

private def neighborhood (q : Point) : List Point :=
  (List.range 85).flatMap fun x : Nat =>
    (List.range 37).map fun y : Nat => (q.1-42+x,q.2-18+y)

private theorem neighbor (h : Wide p q) : p∈neighborhood q := by
  unfold Wide at h
  apply List.mem_flatMap.mpr
  refine ⟨(p.1-(q.1-42)).toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨(p.2-(q.2-18)).toNat,List.mem_range.mpr (by omega),
    by apply Prod.ext <;> dsimp only <;> omega⟩

private theorem count (L : List Point) :
    (L.flatMap neighborhood).length=3145*L.length := by
  have hh : ∀ q, (neighborhood q).length=3145 := by
    intro q
    simp only [neighborhood,List.length_flatMap,List.length_map,List.length_range,
      List.map_const',List.sum_replicate_nat]
  simp only [List.length_flatMap,hh,List.map_const',List.sum_replicate_nat,Nat.mul_comm L.length]

open scoped Classical in
private theorem center_cover {S : Point → Prop} (h : Broken S) {L : List Point}
    (hc : ∀ p, p∈seen (trace s) n → Mixed s n p → ∃ q, q∈L ∧ Wide p q) :
    seen (trace s) n ⊆ (exterior S s n).flatMap wall ++
      [s.pos,trace s (n-1)].flatMap seed ++ L.flatMap neighborhood := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := seen_mem.mp hp
  have leak (j : Nat) (hj : j<n) (hmiss : ¬ S (trace s j)) :
      trace s j∈exterior S s n :=
    List.mem_filter.mpr ⟨seen_mem.mpr ⟨j,hj,rfl⟩,decide_eq_true hmiss⟩
  apply List.mem_append.mpr
  by_cases hn : trace s i∈(exterior S s n).flatMap wall
  · exact Or.inl (List.mem_append.mpr (Or.inl hn))
  by_cases h₀ : Close (trace s i) s.pos
  · exact Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨s.pos,by simp,seed_mem h₀⟩)))
  by_cases h₁ : Close (trace s i) (trace s (n-1))
  · exact Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨trace s (n-1),by simp,seed_mem h₁⟩)))
  have hs : S (trace s i) := by
    apply Classical.byContradiction
    intro he
    exact hn (List.mem_flatMap.mpr ⟨_,leak _ hi he,List.mem_cons.mpr (Or.inl rfl)⟩)
  have hproj := blind (n:=n) h hs (by
    intro j hj hh hy
    apply Classical.byContradiction
    intro he
    exact hn (List.mem_flatMap.mpr ⟨_,leak _ hj he,wall_mem hh hy⟩))
  obtain ⟨q,hq,hw⟩ := hc _ hp ⟨i,hi,rfl,four_colors hi h₀ h₁ hproj⟩
  exact Or.inr (List.mem_flatMap.mpr ⟨q,hq,neighbor hw⟩)

/-- L is chosen once, before the region S. The 3145 cost is the
85-by-37 doubled footprint, not the 43-by-19 witness box itself. -/
theorem packing (s : State) (n : Nat) :
    ∃ L, Packed s n L ∧ ∀ S, Broken S →
      rangeSize s n ≤ 861*(exterior S s n).length+1634+3145*L.length := by
  obtain ⟨L,hL,hc⟩ := select s n (seen (trace s) n)
  refine ⟨L,hL,?_⟩
  intro S h
  have := (seen_nodup _ _).length_le_of_subset (center_cover h hc)
  rw [List.length_append,List.length_append,wall_len,seed_len,count] at this
  exact this

end LangtonsAnt.Picket.Mesh
