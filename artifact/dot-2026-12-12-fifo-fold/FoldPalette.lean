import FoldRank
import FoldQuota

/-!
# Finite normalized FIFO inputs

For a drift (m,d), m > 0, there are at most floor((P+2m)/(4m))
launches at one of every m sufficiently late cuts. The first launch
has normalized height zero. All pairwise differences are even and
have absolute value at most 2 floor(P(m+|d|)/(8m)).
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def bound (v : Point) (P : Nat) := (P+2*v.1.toNat)/(4*v.1.toNat)-1

def radius (v : Point) (P : Nat) := P*(width v).toNat/(8*v.1.toNat)

def alphabet (v : Point) (P : Nat) :=
  (List.range (2*radius v P+1)).map (fun k : Nat => 2*((k:Int)-radius v P))

/-- Pairwise test includes the implicit first launch of height zero. -/
def admissible (v : Point) (P : Nat) (ys : List Int) :=
  decide (ys.length ≤ bound v P) &&
    (0::ys).all (fun x => (0::ys).all (fun y => (alphabet v P).contains (x-y)))

def accepts (v : Point) (P : Nat) (ys : List Int) :=
  admissible v P ys && test v P ys

/-- An elementary finite decision procedure; no efficiency claim. -/
def possible (v : Point) (P : Nat) :=
  (words (alphabet v P) (bound v P)).any (accepts v P)

variable {s : State} {T P i j : Nat} {v : Point} {X : Int} {ys : List Int}

theorem admissible_iff : admissible v P ys=true ↔
    ys.length ≤ bound v P ∧ ∀ x, x∈0::ys → ∀ y, y∈0::ys → x-y∈alphabet v P := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem]

theorem possible_iff : possible v P=true ↔
    ∃ ys, admissible v P ys=true ∧ test v P ys=true := by
  simp only [possible,List.any_eq_true,accepts,Bool.and_eq_true]
  constructor
  · rintro ⟨ys,_,hy⟩
    exact ⟨ys,hy⟩
  · rintro ⟨ys,ha,ht⟩
    obtain ⟨hl,hs⟩ := admissible_iff.mp ha
    refine ⟨ys,mem_words hl ?_,ha,ht⟩
    intro x hx
    have hu := hs x (List.mem_cons_of_mem 0 hx) 0 List.mem_cons_self
    rwa [Int.sub_zero] at hu

private theorem upper {z : Int} (hm : 0<v.1) (hz : z%2=0)
    (h : 4*(v.1*z)≤(P:Int)*width v) :
    z≤2*(radius v P:Int) := by
  by_cases he : z<0
  · omega
  have h₂ : 2*(z/2)=z := by omega
  have h₁ : (z/2).toNat ≤ radius v P := by
    apply (Nat.le_div_iff_mul_le (show 0<8*v.1.toNat by omega)).mpr
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by unfold width;omega)]
    change z/2*(8*v.1)≤(P:Int)*width v
    rw [Int.mul_comm,Int.mul_assoc,show 8=(4:Int)*2 by decide,Int.mul_assoc,
      Int.mul_left_comm 2,h₂]
    exact h
  omega

theorem Panel.in_alphabet (h : Panel s T P v X)
    (hi : Crossing X s i) (hj : Crossing X s j) :
    row s i-row s j ∈ alphabet v P := by
  have hu := upper h.advance (row_even hi hj) (h.height_bound hi hj)
  have hl := upper h.advance (row_even hj hi) (h.height_bound hj hi)
  have he := row_even hi hj
  apply List.mem_map.mpr
  exact ⟨((row s i-row s j)/2+radius v P).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem bound_of_count (hm : 0<v.1) {n : Nat}
    (h : 4*(v.1.toNat*(n+1))≤P+2*v.1.toNat) :
    n≤bound v P := by
  have hu : n+1≤(P+2*v.1.toNat)/(4*v.1.toNat) := by
    apply (Nat.le_div_iff_mul_le (show 0<4*v.1.toNat by omega)).mpr
    rwa [Nat.mul_comm,Nat.mul_assoc]
  unfold bound
  omega

#print axioms possible_iff
#print axioms Panel.in_alphabet
#print axioms bound_of_count

end LangtonsAnt.FreshPieces.Fold
