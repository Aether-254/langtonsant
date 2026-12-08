import S44
open LangtonsAnt
namespace P2
example (i : Nat) (h : i % 2 = 0) : ((i : Int)) % 2 = 0 := by omega
example (i : Nat) (h : i % 2 = 1) : ((i : Int)) % 2 = 1 := by omega
example (i : Nat) (h : ((i : Int)) % 2 = 1) : i % 2 = 1 := by omega
example (i : Nat) : ((i : Int)) % 2 = ((i % 2 : Nat) : Int) := by omega
example (L : Int) (i : Nat) (h : (L - i) % 2 = 0) : L % 2 = 0 ↔ i % 2 = 0 := by omega
end P2
