import TriCheck

/-!
# Small independent kernel obligations covering a complete table
-/
namespace LangtonsAnt.ExposedColumn.Trio

def packet (T : Table) (i n : Nat) : Bool :=
  (List.range n).all fun j => check T (T.select (i+j))

def Block (T : Table) (i j : Nat) : Prop :=
  ∀ t, i ≤ t → t < j → check T (T.select t) = true

theorem packet_block (T : Table) (i j : Nat) (h : packet T i (j-i) = true) :
    Block T i j := by
  intro t hi hj
  have hx := List.all_eq_true.mp h (t-i) (List.mem_range.mpr (by omega))
  rwa [show i+(t-i)=t by omega] at hx

theorem Block.append {T : Table} {i j k : Nat}
    (u : Block T i j) (v : Block T j k) : Block T i k := by
  intro t hi hk
  by_cases h : t<j
  · exact u t hi h
  exact v t (by omega) hk

theorem close {T : Table} (h : T.valid ⟨true,0,0⟩ = true)
    (g : Block T 0 T.count) : Closed T :=
  verified h fun i hi => g i (Nat.zero_le i) hi

#print axioms packet_block
#print axioms close
end LangtonsAnt.ExposedColumn.Trio
