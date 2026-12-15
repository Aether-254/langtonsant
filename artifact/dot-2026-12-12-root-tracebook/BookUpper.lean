import BookSound

/-!
# Uniform upper profile for arbitrary initial states

Translate and rotate together with the cover. Reflect and swap
colors if the first query reads black. This step is used only to
prove an upper bound, so finite support is not required.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (trace rangeSize)

variable {s : State} {A F : List Point} {m n M : Nat} {b : Bool}

theorem shift (h : Covers s n A) :
    Covers (normalize s.dir s.pos s) n (A.map (Adaptive.relocate s)) := by
  intro i hi
  rw [trace,normalize_run]
  exact (Adaptive.relocate_mem _ _ _).mpr (h i hi)

theorem swap (h : Covers s n A) :
    Covers (RangePower.mirror s) n (A.map reflect) := by
  intro i hi
  rw [trace,RangePower.mirror,StripRow.view_run]
  refine List.mem_map.mpr ⟨_,h i hi,?_⟩
  simp [trace,StripRow.view,StripRow.point,StripRow.signed,reflect]

theorem Sparse.shift (h : Sparse s A b F) :
    Sparse (normalize s.dir s.pos s) (A.map (Adaptive.relocate s)) b
      (F.map (Adaptive.relocate s)) := by
  intro q hq he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  apply (Adaptive.relocate_mem _ _ _).mpr
  apply h p hp
  simpa [normalize,Adaptive.relocate,rotateState,translate] using he

theorem Sparse.swap (h : Sparse s A b F) :
    Sparse (RangePower.mirror s) (A.map reflect) (!b) (F.map reflect) := by
  intro q hq he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  refine List.mem_map.mpr ⟨p,h p hp ?_,rfl⟩
  simpa [RangePower.mirror,StripRow.view,StripRow.point,StripRow.signed,StripRow.tint,reflect] using he

theorem anchored (hc : Verified) (hs : Canonical s)
    (ha : A.length≤18) (hf : Sparse s A b F) (h : Covers s n A) :
    n≤chart A.length F.length := by
  by_cases hn : 0<n
  · have ho : O∈A := by simpa only [trace,run_zero,hs.1] using h 0 hn
    cases hb : s.board O
    · exact white hc (Profile.good_white hs hb) ho hb ha hf h
    · have hm : Canonical (RangePower.mirror s) := by
        simp [Canonical,RangePower.mirror,StripRow.view,StripRow.dir,
          StripRow.point,StripRow.signed,hs.1,hs.2,O]
      have hw : (RangePower.mirror s).board O=false := by
        change (!s.board O)=false
        rw [hb];rfl
      have he : O∈A.map reflect := List.mem_map.mpr ⟨O,ho,rfl⟩
      simpa only [List.length_map] using white hc (Profile.good_white hm hw) he hw
        (by simpa only [List.length_map]) hf.swap (swap h)
  · omega

theorem upper (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (hl : F.length≤M) (hf : Sparse s A b F) (h : Covers s n A) :
    n≤chart m M := by
  have ht := anchored hc (normalized _ _ rfl)
    (by simpa only [List.length_map] using Nat.le_trans ha hm) hf.shift (shift h)
  rw [List.length_map,List.length_map] at ht
  exact Nat.le_trans ht (chart_mono ha hm hl)

theorem unrestricted (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (h : Covers s n A) : n≤cap m :=
  Nat.le_trans (upper hc hm ha ha (b:=true) (fun _ hp _ => hp) h) (bounded hm _)

theorem range (hc : Verified) (hm : m≤18)
    (ha : rangeSize s n ≤ m) : n≤cap m :=
  unrestricted hc hm ha (seen_cover s n)

theorem cost (hc : Verified) (hm : m≤18) (hn : cap m<n) (s : State) :
    m+1 ≤ rangeSize s n :=
  Nat.lt_of_not_ge (fun ha => Nat.not_lt_of_ge (range hc hm ha) hn)

end LangtonsAnt.RangePower.Root.TraceBook
