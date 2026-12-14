import FourteenPattern

/-! Cheap witnesses for sparse supports and chosen bit indices.
No logarithm or dense 4096-place support scan is required. -/
namespace LangtonsAnt.Fourteen.Table.SparseBits

def pack : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| pack is

theorem pack_mem (xs : List Nat) (i : Nat) :
    (pack xs).testBit i = true ↔ i∈xs := by
  induction xs with
  | nil => simp [pack]
  | cons j js ih =>
    rw [pack,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=j)]

def cover (m : Nat) (xs : List Nat) : Bool := (m &&& pack xs)==m
def exactPack (m : Nat) (xs : List Nat) : Bool := pack xs==m

theorem mem_of_cover {m i : Nat} {xs : List Nat}
    (hc : cover m xs=true) (hi : m.testBit i=true) : i∈xs := by
  have he : m &&& pack xs=m := eq_of_beq hc
  have hb := congrArg (fun x => x.testBit i) he
  change (m &&& pack xs).testBit i = m.testBit i at hb
  rw [Nat.testBit_and,hi,Bool.true_and] at hb
  exact (pack_mem xs i).1 hb

theorem mem_exact {m i : Nat} {xs : List Nat} (hc : exactPack m xs=true) :
    m.testBit i=true ↔ i∈xs := by
  have he : pack xs=m := eq_of_beq hc
  rw [←he,pack_mem]

theorem all_of_cover {m i : Nat} {xs : List Nat} {go : Nat→Bool}
    (hc : cover m xs=true)
    (hv : xs.all (fun j => !m.testBit j || go j)=true)
    (hi : m.testBit i=true) : go i=true := by
  have h := List.all_eq_true.mp hv i (mem_of_cover hc hi)
  simpa [hi] using h

theorem all_of_exact {m i : Nat} {xs : List Nat} {go : Nat→Bool}
    (hc : exactPack m xs=true) (hv : xs.all go=true) (hi : m.testBit i=true) :
    go i=true :=
  List.all_eq_true.mp hv i ((mem_exact hc).1 hi)

def leastCheck (m i : Nat) : Bool := m.testBit i && (m % 2^i == 0)
def greatestCheck (m i : Nat) : Bool := m.testBit i && (m >>> (i+1) == 0)

theorem least_sound {m i : Nat} (h : leastCheck m i=true) :
    m.testBit i=true ∧ ∀ j<i, m.testBit j=false := by
  obtain ⟨hi,hz⟩ := Bool.and_eq_true_iff.mp h
  have h0 : m%2^i=0 := eq_of_beq hz
  refine ⟨hi,fun j hj => ?_⟩
  have he := congrArg (fun x => x.testBit j) h0
  change (m%2^i).testBit j=(0:Nat).testBit j at he
  rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.zero_testBit] at he
  exact he

theorem greatest_sound {m i : Nat} (h : greatestCheck m i=true) :
    m.testBit i=true ∧ ∀ j, i<j → m.testBit j=false := by
  obtain ⟨hi,hz⟩ := Bool.and_eq_true_iff.mp h
  have h0 : m >>> (i+1)=0 := eq_of_beq hz
  refine ⟨hi,fun j hj => ?_⟩
  have he := congrArg (fun x => x.testBit (j-(i+1))) h0
  change (m >>> (i+1)).testBit (j-(i+1))=(0:Nat).testBit (j-(i+1)) at he
  rw [Nat.testBit_shiftRight,Nat.zero_testBit,show i+1+(j-(i+1))=j by omega] at he
  exact he

#print axioms all_of_cover
#print axioms all_of_exact
#print axioms least_sound
#print axioms greatest_sound
end LangtonsAnt.Fourteen.Table.SparseBits
