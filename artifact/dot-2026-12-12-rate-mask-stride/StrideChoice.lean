import StrideOrbit

/-!
# Choosing the denser marked parity deterministically
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

def lane (l : List Bool) :=
  if (offsets l 0).length≥(offsets l 1).length then 0 else 1

def fee (l : List Bool) := (offsets l (lane l)).length

def anchor (l : List Bool) := (offsets l (lane l)).headD 0

private theorem partition (l : List Bool) (r : List Nat) :
    (r.filter (atBit l)).length=
      (r.filter fun i => atBit l i && decide (i%2=0)).length+
      (r.filter fun i => atBit l i && decide (i%2=1)).length := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    have hm : i%2=0 ∨ i%2=1 := by omega
    rcases hm with hm|hm <;> cases hb : atBit l i <;> simp [List.filter,hm,hb,ih] <;> omega

theorem fee_max (l : List Bool) :
    fee l=max (offsets l 0).length (offsets l 1).length := by
  unfold fee lane
  split <;> omega

theorem split_fees (l : List Bool) :
    amount l=(offsets l 0).length+(offsets l 1).length ∧
      amount l-fee l=min (offsets l 0).length (offsets l 1).length := by
  have h : amount l=(offsets l 0).length+(offsets l 1).length := partition l _
  rw [fee_max]
  omega

variable {l : List Bool}

theorem amount_pos (h : true∈l) : 0<amount l := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  apply List.length_pos_of_mem (a:=i)
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by unfold half;split <;> omega),?_⟩
  rw [atBit,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi,he];rfl

theorem anchor_data (h : true∈l) :
    anchor l<2*half l.length ∧ atBit l (anchor l)=true ∧ speed l (anchor l)=fee l := by
  have hp : 0<fee l := by
    have := amount_pos h
    have hh := (split_fees l).1
    rw [fee_max]
    omega
  have hm : anchor l∈offsets l (lane l) := by
    unfold anchor
    unfold fee at hp
    have aux (xs : List Nat) (hx : 0<xs.length) : xs.headD 0∈xs := by
      cases xs with
      | nil => contradiction
      | cons i l => exact List.mem_cons_self
    exact aux _ hp
  obtain ⟨hd,ha⟩ := List.mem_filter.mp hm
  rw [Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ⟨List.mem_range.mp hd,ha.1,by rw [speed,ha.2];rfl⟩

theorem heaviest (h : Occurs l) : Found l (half l.length) (fee l) (anchor l) := by
  obtain ⟨hd,ha,he⟩ := anchor_data h.mark
  exact he ▸ witness h hd ha

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.fee_max
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.split_fees
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.amount_pos
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.anchor_data
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.heaviest
