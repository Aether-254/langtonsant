import QuietRankCharge

/-!
# Exact criterion for the envelope to equal the square bill

Equality is for the computed lower bound, not for the actual
area. A small measured surplus over the square law forces
spatial constraints on every tail of every hue class.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open RangePower.Root.Phase (Hue hue part total)
open HueArea (energy)
noncomputable section

def Regular (s : State) (n : Nat) (xs : List Point) :=
  ∀ D, 0<size s n xs D → D≤1+2*(xs.length-size s n xs D)

variable {s : State} {xs : List Point} {p : Point} {n B j : Nat}

theorem ordinary (hd : xs.Nodup) (h : Regular s n xs) (hj : 0<j) (hm : j≤xs.length) :
    height s n xs j=1+2*(xs.length-j) := by
  refine Nat.le_antisymm ((exact_height hd hj).mpr ?_) (base hd hj hm s n)
  intro D hr
  have hs : size s n xs D≤xs.length := List.length_filter_le _ _
  have := h D (by omega)
  omega

theorem cheap (hd : xs.Nodup) (h : Regular s n xs) (hj : j≤xs.length) :
    bill s n xs j+j*j=2*j*xs.length := by
  induction j with
  | zero => simp [bill]
  | succ j ih =>
    have := ih (by omega)
    rw [bill,ordinary hd h (by omega) hj]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem free (h : ∀ D, fee s n xs D=0) : Regular s n xs := by
  intro D hr
  have hh := h D
  unfold fee at hh
  dsimp only at hh
  apply Classical.byContradiction
  intro hn
  have := Nat.mul_pos hr (by unfold premium;omega : 0<premium xs.length (size s n xs D) D)
  omega

theorem equals (hd : xs.Nodup) :
    price s n xs=xs.length*xs.length ↔ Regular s n xs := by
  constructor
  · intro he
    apply free
    intro D
    have hh := gain hd s n D
    rw [he] at hh
    unfold fee
    dsimp only
    omega
  intro hr
  have hh := cheap hd hr (Nat.le_refl _)
  rw [Nat.mul_assoc] at hh
  unfold price
  omega

theorem exact_bill (hd : xs.Nodup) :
    cost s n xs=energy xs ↔ ∀ C, Regular s n (part C xs) := by
  constructor
  · intro he C
    apply free
    intro D
    have := shifted hd s n C D
    omega
  intro hr
  exact congrArg total (funext (fun C => (equals (hd.filter _)).mpr (hr C)))

theorem near (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ha : volume s n xs<4*(energy xs+B+1)) :
    (∀ d, bundle s n xs d≤B) ∧
      (∀ p∈xs, radius s n p+1≤2*(part (hue p) xs).length+B) := by
  have := four hd hb
  constructor
  · intro d
    have := augmented hd s n d
    omega
  intro p hp
  have := outlier hd hp s n
  omega

theorem rigidity (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (ha : volume s n xs<4*energy xs+4) :
    ∀ C, Regular s n (part C xs) := by
  have := four hd hb
  have := energy_le hd s n
  exact (exact_bill hd).mp (by omega)

end
end LangtonsAnt.BlackCountBound.Sluice.RankArea
