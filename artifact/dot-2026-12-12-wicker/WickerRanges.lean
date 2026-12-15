import WickerUnits

/-!
# Exact index chart for all three rows and both turning caps
-/
namespace LangtonsAnt.Pigment.Wicker
open Loom
set_option maxHeartbeats 1400000
variable {i j m t : Nat}

def startA (i : Nat) := 8*i
def startB (m i : Nat) := 8*m+16+8*(m-1-i)
def startC (m i : Nat) := 16*m+32+8*i

def weave (m : Nat) (x y z : Feed) := triple (cells m x) (cells m y) (cells m z)

theorem weave_len (m : Nat) (x y z : Feed) : (weave m x y z).length=24*m+32 := by
  rw [weave,(full_size (by simp [cells_len]) (by simp [cells_len])).1,cells_len]

theorem widths (m : Nat) (x y : Feed) :
    (Quilt.left (cells m x)).length=8*m ∧
    (Quilt.left (cells m x)++up).length=8*m+16 ∧
    (lowPair (cells m x) (cells m y)).length=16*m+16 := by
  have a := (Quilt.front_size (cells m x)).1
  have b := (middle_size (cells m y)).1
  rw [cells_len] at a b
  refine ⟨a,?_,?_⟩
  · rw [List.length_append,a];rfl
  rw [lowPair,List.length_append,List.length_append,a,b,show up.length=16 by rfl]
  omega

theorem entryA (x y z : Feed) (a : i<m) (b : j<8) :
    bit (weave m x y z) (startA i+j)=bit (Quilt.head (x i)) j := by
  obtain ⟨l,w,h⟩ := widths m x y
  rw [weave,triple,startA,first (by omega),lowPair,first (by omega),first (by omega),
    low_unit (by rw [cells_len];exact a) b,cells_at x a]

theorem entryB (x y z : Feed) (a : i<m) (b : j<8) :
    bit (weave m x y z) (startB m i+j)=bit (reply (y i)) j := by
  obtain ⟨_,w,h⟩ := widths m x y
  rw [weave,triple,startB,first (by omega),lowPair,second (by omega),w,
    show 8*m+16+8*(m-1-i)+j-(8*m+16)=8*((cells m y).length-1-i)+j by
      rw [cells_len];omega,
    mid_unit (by rw [cells_len];exact a) b,cells_at y a]

theorem entryC (x y z : Feed) (a : i<m) (b : j<8) :
    bit (weave m x y z) (startC m i+j)=bit (crest (z i)) j := by
  obtain ⟨_,_,h⟩ := widths m x y
  have q : across.length=16 := rfl
  rw [weave,triple,startC,second (by omega),h,second (by omega),q,
    show 16*m+32+8*i+j-(16*m+16)-16=8*i+j by omega,
    high_unit (by rw [cells_len];exact a) b,cells_at z a]

theorem up_bit (m : Nat) (x y z : Feed) (b : j<16) :
    bit (weave m x y z) (8*m+j)=bit up j := by
  obtain ⟨l,w,h⟩ := widths m x y
  rw [weave,triple,first (by omega),lowPair,first (by omega),second (by omega),
    l,show 8*m+j-8*m=j by omega]

theorem across_bit (m : Nat) (x y z : Feed) (b : j<16) :
    bit (weave m x y z) (16*m+16+j)=bit across j := by
  obtain ⟨_,_,h⟩ := widths m x y
  rw [weave,triple,second (by omega),h,show 16*m+16+j-(16*m+16)=j by omega,
    first (by exact b)]

theorem locate (h : t<24*m+32) :
    (∃ i<m, ∃ j<8, t=startA i+j) ∨ (∃ j<16, t=8*m+j) ∨
    (∃ i<m, ∃ j<8, t=startB m i+j) ∨ (∃ j<16, t=16*m+16+j) ∨
    (∃ i<m, ∃ j<8, t=startC m i+j) := by
  by_cases a : t<8*m
  · exact .inl ⟨t/8,by omega,t%8,by omega,by unfold startA;omega⟩
  right
  by_cases b : t<8*m+16
  · exact .inl ⟨t-8*m,by omega,by omega⟩
  right
  by_cases c : t<16*m+16
  · exact .inl ⟨m-1-((t-(8*m+16))/8),by omega,t%8,by omega,by unfold startB;omega⟩
  right
  by_cases d : t<16*m+32
  · exact .inl ⟨t-(16*m+16),by omega,by omega⟩
  exact .inr ⟨(t-(16*m+32))/8,by omega,t%8,by omega,by unfold startC;omega⟩

#print axioms weave_len
#print axioms entryA
#print axioms entryB
#print axioms entryC
#print axioms locate
end LangtonsAnt.Pigment.Wicker
