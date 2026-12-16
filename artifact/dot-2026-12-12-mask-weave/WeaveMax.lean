import WeaveChain

/-!
# Sampling at the largest whole-stride spacing covered by a transcript
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

/-- The largest number of whole L-steps in one M-read transcript. -/
def stride (m : List Bool) := window (half m.length) (fee m)/(2*half m.length)

def packets (m : List Bool) (k : Nat) := (k+stride m-1)/stride m

def select (m : List Bool) (xs : List Nat) (k : Nat) :=
  let a := xs.toArray
  samples (fun i => a[i]?.getD 0) (stride m) (packets m k)

variable {m : List Bool} {x : Nat → Nat} {k n : Nat}

theorem maximum (hx : Path (advance m) x) :
    9≤stride m ∧ ∀ j, j≤stride m ↔ tick (half m.length) j≤window (half m.length) (fee m) := by
  have hh (j : Nat) : j≤stride m ↔ tick (half m.length) j≤window (half m.length) (fee m) := by
    rw [stride,Nat.le_div_iff_mul_le (raw hx).positive,Nat.mul_comm j,tick]
  exact ⟨(hh 9).mpr (broad ((raw hx).rail 0)),hh⟩

theorem needed (h : 0<stride m) : packets m k≤n ↔ k≤stride m*n := by
  rw [packets,Nat.div_le_iff_le_mul h,Nat.mul_comm n]
  omega

theorem sparse_count (h : 9≤stride m) (k : Nat) : packets m k≤(k+8)/9 := by
  rw [needed (by omega : 0<stride m)]
  exact Nat.le_trans (by omega : k≤9*((k+8)/9)) (Nat.mul_le_mul_right _ h)

theorem inside (h : 0<stride m) {j : Nat} (hj : j<packets m k) : stride m*j<k :=
  Nat.lt_of_not_ge (fun he => Nat.not_le_of_gt hj ((needed h).mpr he))

theorem selected (x : Nat → Nat) (k : Nat) (h : 0<stride m) :
    select m ((List.range k).map x) k=samples x (stride m) (packets m k) := by
  unfold select samples
  apply List.map_congr_left
  intro j hj
  simp [List.getElem?_range (inside h (List.mem_range.mp hj))]

theorem from_chain (hx : Path (advance m) x) (k : Nat) :
    let xs := chain (advance m) k (x 0)
    let t := panel (body m (x 0)) (tick (half m.length) k)
    xs.length=k ∧ gather m xs=t ∧
      (select m xs k).length=packets m k ∧
      gatherAt m (stride m) k (select m xs k)=t := by
  obtain ⟨hd,hl⟩ := maximum hx
  have hp : 0<stride m := by omega
  have hn := (needed (k:=k) hp).mp (Nat.le_refl _)
  dsimp only
  rw [route hx,selected x k hp,all hx,sparse hx ((hl _).mp (Nat.le_refl _)) hn]
  simp [samples]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.maximum
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.needed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.sparse_count
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.inside
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.selected
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave.from_chain
