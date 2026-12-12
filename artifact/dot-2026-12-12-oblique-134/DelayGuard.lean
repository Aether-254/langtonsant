import DelayCross
import RankedPeek

/-! # Cardinality lookahead for the three delayed vertical charges

At the next layer let (a,b,c) be the current three vertical
obligations. The horizontal obligation has size x = a+c−b.
After a new vertical charge z, the next horizontal obligation
has size y = b+z−c. The alternating count test on (a,x,z,y)
is a cheap necessary condition independent of the matrix.
-/
namespace LangtonsAnt.RankPorts.Delay

private theorem lane_symm {p : Bool} {i o u v : Nat}
    (h : laneOK p i o u v = true) : laneOK p o i v u = true := by
  simp only [laneOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h ⊢
  omega

private theorem lane_count {p : Bool} {xs : List (Event Int)} (ha : Alternating p xs)
    (hg : Gapped xs) :
    laneOK p (port true true xs).length (port true false xs).length
      (port false true xs).length (port false false xs).length = true := by
  have he : Legal p (fun _ => xs) := fun _ => ⟨ha,hg⟩
  exact (Bool.and_eq_true_iff.mp (compatible_ok he)).1

def ok (p : Bool) (a b c z : Nat) : Bool :=
  b+z > 0 && c ≤ b+z && laneOK p a (a+c-b) z (b+z-c)

def first (p : Bool) (a b c : Nat) : Nat :=
  max (1-b) ((Peek.laneMin p a (a+c-b) + c + 1 - b)/2)

theorem first_ok {p : Bool} {a b c z : Nat} (h : ok p a b c z = true) :
    first p a b c ≤ z := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have := (Peek.lane_ok h.2).1
  unfold first
  omega

def feasible : Nat → Bool → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, n, m, _, _, _ => decide (Window.floorCost n ≤ m)
  | k+1, p, n, m, a, b, c =>
    if n = 0 then true else
      let z₀ := first p a b c
      let rest := Window.floorCost (n-1)
      (List.range (m+1-(z₀+rest))).any fun j =>
        let z := z₀+j
        ok p a b c z && feasible k (!p) (n-1) (m-z) b c z

namespace Window
variable {w : Word} (v : Window w)

def long (s : Bool) (d : Nat) := (v.front s d).long.length

theorem next_horizontal (s : Bool) (d : Nat) :
    (v.front s d).short.length = v.long s d + v.long s (d+2) - v.long s (d+1) := by
  have hh := v.balance s d
  rw [v.front_one,v.front_two] at hh
  unfold long
  omega

theorem count_ok (s : Bool) {d : Nat} (hd : d+1 ≤ v.span) :
    ok (odd d) (v.long s d) (v.long s (d+1)) (v.long s (d+2)) (v.charge s d) = true := by
  have hh := v.balance s (d+1)
  rw [v.front_one,v.front_two] at hh
  change (v.front s (d+1)).short.length + v.long s (d+2) = v.long s (d+1) + v.charge s d at hh
  have hl := v.live s (by omega : 0 < d+1) hd
  rw [v.front_two] at hl
  change 0 < v.long s (d+1) + v.charge s d at hl
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hl,by omega⟩,?_⟩
  rw [← v.next_horizontal, show v.long s (d+1) + v.charge s d - v.long s (d+2) =
    (v.front s (d+1)).short.length by omega, v.charge_far, v.charge_short]
  have ha := lane_count (v.legal s d).1 (v.legal s d).2.1
  have hi := v.front_in s d
  have ho := v.front_out s d
  unfold long
  cases he : horiz w.q d
  · simp only [he,Buffer.incoming,Buffer.outgoing,Bool.false_eq_true,↓reduceIte] at hi ho
    rw [hi,ho]
    exact lane_symm ha
  · simp only [he,Buffer.incoming,Buffer.outgoing,↓reduceIte] at hi ho
    rw [hi,ho]
    exact ha

theorem feasible_ok (s : Bool) (k d n m : Nat)
    (hw : d+n ≤ v.span) (hc : v.cost s (d+n) ≤ v.cost s d + m) :
    feasible k (odd d) n m (v.long s d) (v.long s (d+1)) (v.long s (d+2)) = true := by
  induction k generalizing d n m with
  | zero =>
    have := v.reserve s d n hw
    rw [feasible,decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [feasible]
    split
    · rfl
    have ho := v.count_ok s (d := d) (by omega)
    have h₀ := first_ok ho
    have hr := v.reserve s (d+1) (n-1) (by omega)
    rw [show d+1+(n-1) = d+n by omega,v.cost_step s d] at hr
    let j := first (odd d) (v.long s d) (v.long s (d+1)) (v.long s (d+2))
    have hj : j ≤ v.charge s d := h₀
    apply List.any_eq_true.mpr
    refine ⟨v.charge s d-j,List.mem_range.mpr (by unfold j; omega),?_⟩
    dsimp only
    rw [show j + (v.charge s d - j) = v.charge s d by omega, ho, Bool.true_and]
    have hp : (!(odd d)) = odd (d+1) := by
      by_cases h : d%2=1
      · simp [odd,h,show (d+1)%2 ≠ 1 by omega]
      · simp [odd,h,show (d+1)%2 = 1 by omega]
    rw [hp]
    apply ih (d+1) (n-1) (m - v.charge s d) (by omega)
    rw [show d+1+(n-1) = d+n by omega,v.cost_step s d]
    omega

end Window
end LangtonsAnt.RankPorts.Delay
