import LangtonsAnt

/-!
Choose a parity-compatible row at a prescribed station and then its last
column under an integer linear cap. Used for either orientation.
-/
namespace LangtonsAnt.Oblique.Meridian
theorem boundary (s : State) (U X d c m : Int)
    (hd : 0<d) (hc : 0<c) (hm : 2*d ≤ m*c) :
    ∃ p : Point, X≤p.1 ∧ p.1<X+m ∧ (weight p+1)%2=axisParity s ∧
      0≤U-(d*weight p+c*p.1) ∧ U-(d*weight p+c*p.1)<c := by
  let y := axisParity s-1
  let v := U-d*y-c*X
  let H := y+2*(v/(2*d))
  let u := U-d*H-c*X
  have hu : u=v%(2*d) := by
    change U-d*(y+2*(v/(2*d)))-c*X=_
    rw [Int.mul_add,←Int.mul_assoc,Int.mul_comm d 2]
    have hz := Int.emod_add_mul_ediv v (2*d)
    unfold v at hz ⊢
    omega
  have hu₀ : 0≤u := by rw [hu];exact Int.emod_nonneg _ (by omega)
  have hu₁ : u<2*d := by rw [hu];exact Int.emod_lt_of_pos _ (by omega)
  let n := u/c
  have hn : 0≤n := Int.ediv_nonneg hu₀ (by omega)
  have hn' : n<m := by
    by_cases hh : m≤n
    · have hv := Int.mul_le_mul_of_nonneg_right hh (by omega : 0≤c)
      rw [Int.mul_comm n] at hv
      have hz := Int.emod_add_mul_ediv u c
      have hd := Int.emod_nonneg u (by omega : c≠0)
      unfold n at hv
      omega
    · omega
  let p : Point := (X+n,H-(X+n))
  have hx : p.1=X+n := rfl
  have hh : weight p=H := by simp only [weight,p];omega
  refine ⟨p,by omega,by omega,?_,?_⟩
  · rw [hh]
    unfold H y axisParity
    omega
  · have he : U-(d*weight p+c*p.1)=u%c := by
      rw [hh,hx,Int.mul_add c]
      have hz := Int.emod_add_mul_ediv u c
      unfold n
      unfold u at hz ⊢
      omega
    rw [he]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hc⟩


#print axioms boundary
end LangtonsAnt.Oblique.Meridian
