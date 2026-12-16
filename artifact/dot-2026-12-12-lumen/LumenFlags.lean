import LumenTrace
import InletReceipt

/-!
# Partition of the nineteen bits

Five sites in INLET's receipt, ten further tests, three more
upper-lane whites and the site just below the white gap.
-/
namespace LangtonsAnt.Pigment.Lumen
set_option maxHeartbeats 730000
variable {b : Board}

def Extras (b : Board) :=
    b (-5,0)=true ∧
    b (-5,1)=true ∧
    b (-4,-1)=true ∧
    b (-3,-1)=true ∧
    b (-3,0)=true ∧
    b (-4,0)=false ∧
    b (-4,2)=false ∧
    b (-3,1)=false ∧
    b (-2,-2)=false ∧
    b (-1,-2)=false

theorem full : Receipt b ↔ Bight.Rear b ∧ Extras b ∧
    b (-4,3)=false ∧ b (-3,2)=false ∧ b (-2,1)=false ∧ b (-4,1)=false := by
  constructor
  · intro h
    exact ⟨⟨h (0,-1) (by decide),
      h (-1,-1) (by decide),
      h (-1,0) (by decide),
      h (-2,0) (by decide),
      h (-2,-1) (by decide)⟩,
      ⟨h (-5,0) (by decide),
      h (-5,1) (by decide),
      h (-4,-1) (by decide),
      h (-3,-1) (by decide),
      h (-3,0) (by decide),
      h (-4,0) (by decide),
      h (-4,2) (by decide),
      h (-3,1) (by decide),
      h (-2,-2) (by decide),
      h (-1,-2) (by decide)⟩,
      h (-4,3) (by decide),
      h (-3,2) (by decide),
      h (-2,1) (by decide),
      h (-4,1) (by decide)⟩
  rintro ⟨⟨s18,s17,s7,s6,s5⟩,⟨s0,s1,s2,s3,s4,s8,s10,s12,s14,s16⟩,s11,s13,s15,s9⟩ p m
  simp only [rear,List.mem_append,black,white,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18

#print axioms full
end LangtonsAnt.Pigment.Lumen
