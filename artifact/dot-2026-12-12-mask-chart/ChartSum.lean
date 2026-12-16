import ChartCensus

/-!
# Exact census of cycle vertices and a single global budget for all breaks
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

def census (f : Nat → Option Nat) (C : Nat) (r : Nat → Nat) :=
  (List.range C).flatMap (part f r)

variable {f : Nat → Option Nat} {r b : Nat → Nat} {C z k : Nat}

theorem no_overlap (h : Guide f r b) {zs : List Nat} (hn : zs.Nodup) :
    (zs.flatMap (part f r)).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨distinct h z,ih hn,fun a ha v hb he => ?_⟩
    subst v
    obtain ⟨w,hw,hs⟩ := List.mem_flatMap.mp hb
    have hh := (owner h ha).symm.trans (owner h hs)
    exact hz (hh.symm ▸ hw)

theorem census_iff (hf : Closed f C) (h : Guide f r b) :
    z∈census f C r ↔ ∃ k, Circuit f z k := by
  unfold census
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u,_,hz⟩
    obtain ⟨i,hi,hw⟩ := (part_iff h).mp hz
    exact ⟨_,rotate (circuit h (paid (Nat.zero_lt_of_lt hi))) hw⟩
  rintro ⟨k,hc⟩
  obtain ⟨hi,hw,hy⟩ := selected h hc
  have hs := (cost_iff.mp hy).2
  obtain ⟨_,y,he,_⟩ := hy
  refine ⟨b z,List.mem_range.mpr (hf _ _ he).1,(part_iff h).mpr ?_⟩
  have hh := back hc.2.1 (Nat.le_of_lt hi) hw
  rw [Turns.loop_mod (rotate hc hw).2.1 (k-r z)] at hh
  exact ⟨_,by rw [hs];apply Nat.mod_lt;exact hc.1,hh⟩

theorem total (hf : Closed f C) (h : Guide f r b) :
    ((List.range C).map (cost f r)).sum≤C := by
  have hs (i : Nat) (hi : i∈census f C r) : i∈List.range C := by
    obtain ⟨_,hc⟩ := (census_iff hf h).mp hi
    obtain ⟨x,hx,rfl,_⟩ := circuit_iff.mp hc
    exact List.mem_range.mpr (hf _ _ (hx 0)).1
  have ht := Punch.Bright.sub_count (no_overlap h (List.nodup_range (n:=C))) hs
  simpa [List.length_flatMap,part_size] using ht

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.no_overlap
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.census_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Chart.total
