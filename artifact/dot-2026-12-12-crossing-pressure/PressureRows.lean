import PressureSquare

/-!
# Uniform relative bounds on every cut and every row

These estimates use only the time spent in the upper half-plane.
The lower half-plane is unrestricted, even between two upper visits.
-/

namespace LangtonsAnt.Mouth
open StripFive.Leak (above)
noncomputable section

variable {X Y Z : Int} {s : State} {n K : Nat}

theorem upper_mono (s : State) (n : Nat) (h : Y≤Z) :
    upper Z s n ≤ upper Y s n :=
  tally_mono (by intro p; omega) s n

theorem square_at (hK : above X Y s n ≤ K) (hZ : Y≤Z) :
    let D := crossings Z s n - 22*K
    D*D+44*D ≤ 60*upper Y s n + 45 := by
  have ht := above_mono X s n hZ
  have := localized_square (X:=X) (Y:=Z) (s:=s) (n:=n) (K:=K) (by omega)
  have := upper_mono s n hZ
  omega

theorem Strip.square_at (hb : Strip X Y s n) (hZ : Y≤Z) :
    crossings Z s n * crossings Z s n + 44 * crossings Z s n ≤ 60 * upper Y s n + 45 := by
  have := Mouth.square_at (Nat.le_of_eq hb.clear) hZ
  simpa only [Nat.mul_zero,Nat.sub_zero] using this

private theorem double_estimate (M V A : Nat) (hm : M*M+44*M ≤ 60*A+45)
    (hv : V≤2*M+1) : V*V+86*V≤240*A+267 := by
  have hh := Nat.mul_le_mul hv hv
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_left_comm M 2 M] at hh
  omega

theorem row_square_with_gaps (hK : above X Y s n ≤ K) (hZ : Y≤Z) :
    let D := tally (fun p => p.2=Z) s n - 44*K
    D*D+86*D ≤ 240 * upper Y s n + 267 := by
  have hi : initial Z s ≤ 1 := by unfold initial; split <;> omega
  have hv := row_visits Z s n
  by_cases h : crossings Z s n ≤ crossings (Z+1) s n
  · exact double_estimate _ _ _ (square_at hK (Z:=Z+1) (by omega)) (by omega)
  exact double_estimate _ _ _ (square_at hK hZ) (by omega)

theorem Strip.row_square (hb : Strip X Y s n) (hZ : Y≤Z) :
    let V := tally (fun p => p.2=Z) s n
    V*V+86*V ≤ 240 * upper Y s n + 267 := by
  have := row_square_with_gaps (Nat.le_of_eq hb.clear) hZ
  simpa only [Nat.mul_zero,Nat.sub_zero] using this

/-- The additive 45 in the crossing bound cannot be decreased:
the terminal point may be the only point on the upper side. -/
theorem endpoint_sharp : ∃ s, Strip 0 1 s 1 ∧ crossings 1 s 1=1 ∧ upper 1 s 1=0 := by
  let s : State := ⟨fun _=>false,(0,0),.west⟩
  refine ⟨s, ?_, rfl, ?_⟩
  · intro i hi
    rw [show i=0 by omega]
    simp [s]
  · rw [upper,tally_step]
    simp [s,tally,times]

end
end LangtonsAnt.Mouth
