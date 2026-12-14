import PassageWeight

/-!
# Integer minimization of the layer bound

Choose the nearest positive integer d to r/(2B) when r≥B. The
rounding costs at most B²; the four-tick central slot saves 4B².
-/
namespace LangtonsAnt.FinitePassage.Catalogue

private theorem nearer {r u B : Nat} (hr : r≤u) (hu : u≤r+B) :
    r*r+u*u ≤ 2*r*u+B*B := by
  let k := u-r
  have hb : k≤B := by dsimp [k];omega
  have he : u=r+k := by dsimp [k];omega
  have hh := Nat.mul_le_mul hb hb
  rw [he,Nat.mul_assoc 2 r _]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm k r]
  omega

private theorem square_gap {r u B : Nat} (hr : r≤u+B) (hu : u≤r+B) :
    r*r+u*u ≤ 2*r*u+B*B := by
  by_cases h : r≤u
  · exact nearer h hu
  have ht := nearer (show u≤r by omega) hr
  rw [Nat.mul_right_comm 2 u r,Nat.add_comm (u*u)] at ht
  exact ht

private theorem square_gain {r B N : Nat} (hb : 0<B) (he : B≤r)
    (hh : ∀ d : Nat, 0<d → 4*d*r+4*B≤N+4*d*d*B) :
    r*r+3*B*B≤N*B := by
  let d := (r+B)/(2*B)
  have hl : 2*B*d≤r+B := Nat.mul_div_le _ _
  have hr : r+B<2*B*(d+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_succ] at hr
  have hd : 0<d := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hr;omega)
  have hs := square_gap (show r≤2*B*d+B by omega) hl
  have hw := Nat.mul_le_mul_right B (hh d hd)
  rw [Nat.add_mul,Nat.add_mul] at hw
  have h₁ : 4*d*r*B=2*r*(2*B*d) := by rw [show 4=2*2 by decide];ac_rfl
  have h₂ : 4*d*d*B*B=2*B*d*(2*B*d) := by rw [show 4=2*2 by decide];ac_rfl
  rw [h₁,h₂,Nat.mul_assoc 4 B B] at hw
  rw [Nat.mul_assoc 3 B B]
  omega

/-- Capacity of a parent with child cap B and available time N. -/
def gained (N B : Nat) : Nat :=
  if 4*B≤N then Nat.sqrt (N*B-3*B*B) else N/4

private theorem le_sqrt {r n : Nat} (h : r*r≤n) : r≤Nat.sqrt n := by
  by_cases hh : r≤Nat.sqrt n
  · exact hh
  have ht : (Nat.sqrt n).succ≤r := by omega
  have he := Nat.le_trans (Nat.mul_le_mul ht ht) h
  exact (Nat.not_le.mpr (Nat.lt_succ_sqrt n) he).elim

theorem gained_square (N B : Nat) : gained N B*gained N B ≤ N*B := by
  unfold gained
  split
  · exact Nat.le_trans (Nat.sqrt_le _) (Nat.sub_le _ _)
  · exact Nat.mul_le_mul (by omega) (by omega)

/-- Subtree-size inequality, using only integer arithmetic. -/
theorem weighted_cap {P : Int → Int → Prop} {f : Int → Nat} {B N : Nat}
    {xs : List Int} (hn : xs.Nodup) (hs : (xs.map f).sum≤N)
    (hc : ∀ X∈xs, 4≤f X ∧ ∃ z, P z X ∧ -(f X:Int)≤4*z ∧ 4*z≤(f X:Int))
    (hb : ∀ z, ∀ ys : List Int, ys.Nodup → (∀ X∈ys, X∈xs ∧ P z X) → ys.length≤B)
    (hp : 0<B) : xs.length ≤ gained N B := by
  have hw (d : Nat) (hd : 0<d) := weighted_linear hn hs hc hb hd
  unfold gained
  split
  · next h =>
    apply le_sqrt
    by_cases he : B≤xs.length
    · have hh := square_gain hp he hw
      omega
    have hr := Nat.mul_le_mul (show xs.length≤B by omega) (show xs.length≤B by omega)
    have hn' := Nat.mul_le_mul_right B h
    rw [Nat.mul_assoc 4 B B] at hn'
    rw [Nat.mul_assoc 3 B B]
    omega
  · have ht := hw 1 (by decide)
    omega

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.gained_square
#print axioms LangtonsAnt.FinitePassage.Catalogue.weighted_cap
