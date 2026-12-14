import NearEnvelope

/-!
# Placing an aligned oblique barrier within bounded distance
-/

namespace LangtonsAnt.NearAxis.Flux

/-- Vertical period of a level on a fixed checkerboard class. -/
def pitch (a b : Int) := 2*a/gap a b

theorem pitch_pos {a : Int} (ha : 0<a) (b : Int) : 0<pitch a b := by
  exact Int.ediv_pos_of_pos_of_dvd (by omega) (by unfold gap; omega)
    (Int.gcd_dvd_left _ _)

private theorem parallel (a b : Int) :
    (a+b)*pitch a b=2*a*((a+b)/gap a b) := by
  have hx : gap a b*pitch a b=2*a :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hy : gap a b*((a+b)/gap a b)=a+b :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  calc
    _ = gap a b*((a+b)/gap a b)*pitch a b := by rw [hy]
    _ = gap a b*pitch a b*((a+b)/gap a b) := Int.mul_right_comm _ _ _
    _ = _ := by rw [hx]

private theorem translate (a b u Y t : Int) :
    a*(u+pitch a b*t-2*(((a+b)/gap a b)*t))+b*(Y+pitch a b*t) = a*u+b*Y := by
  have hz := congrArg (fun q : Int => q*t) (parallel a b)
  simp only [Int.mul_assoc, Int.add_mul] at hz
  rw [Int.mul_sub,Int.mul_add,Int.mul_add,Int.mul_left_comm a 2]
  omega

/-- Consecutive aligned opportunities are at most pitch rows apart.
No primitivity assumption; rescaling the normal does not increase this
bound. -/
theorem bounded_placement {a b : Int} (ha : 0<a) (hb : 0≤b) (L Y₀ p : Int) :
    ∃ u Y : Int, Y₀-pitch a b<Y ∧ Y≤Y₀ ∧ (u+Y)%2=p%2 ∧
      L-gap a b≤a*u+b*Y ∧ a*u+b*Y<L := by
  obtain ⟨u,Y,_,hp,hl,hu⟩ := placement ha hb L Y₀ p
  let t := (Y₀-Y)/pitch a b
  have h := pitch_pos ha b
  have he : pitch a b*t + (Y₀-Y)%pitch a b=Y₀-Y := by
    rw [Int.mul_comm]
    exact Int.ediv_mul_add_emod _ _
  have h₀ := Int.emod_nonneg (Y₀-Y) (show pitch a b≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (Y₀-Y) h
  refine ⟨u+pitch a b*t-2*(((a+b)/gap a b)*t),Y+pitch a b*t,
    by omega,by omega,by omega,?_⟩
  rw [translate]
  exact ⟨hl,hu⟩

end LangtonsAnt.NearAxis.Flux
