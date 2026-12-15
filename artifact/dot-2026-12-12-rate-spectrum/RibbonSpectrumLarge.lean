import RibbonSpectrumGcd

/-!
# At most one hit on a large-gcd residue class

The four target marks have distinct reductions modulo 8 and
modulo 13. A divisor of 104 carrying either factor sees at most
one of them during a single pass around its residue class.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

open Signal

variable {g : Nat}

theorem repeat_count {f : Nat → Bool} {K : Nat} (h : ∀ i, f (i+K)=f i) (m : Nat) :
    count f 0 (K*m)=m*count f 0 K := by
  induction m with
  | zero => simp [count]
  | succ m ih => rw [Nat.mul_succ,count_add,ih,count_cycle f h (0+K*m),Nat.succ_mul]

theorem fold_count (hd : g∣104) (p : Nat) :
    occ g p=g*count (orbit p g) 0 (104/g) := by
  have hh (i : Nat) : orbit p g (i+104/g)=orbit p g i := by
    rw [orbit,orbit,Nat.mul_add,Nat.mul_div_cancel' hd,←Nat.add_assoc,
      pulse_lag (Nat.dvd_refl 104)]
  have he := repeat_count hh g
  rwa [Nat.div_mul_cancel hd] at he

theorem unique_count {f : Nat → Bool} {n : Nat}
    (h : ∀ i<n, ∀ j<n, f i=true → f j=true → i=j) : count f 0 n≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [count_succ,Nat.zero_add]
    split
    next hn =>
      have he : count f 0 n=0 := by
        rw [count,List.length_eq_zero_iff,List.filter_eq_nil_iff]
        intro i hi
        rw [List.mem_range] at hi
        rw [Nat.zero_add]
        exact fun hf => Nat.ne_of_lt hi (h i (by omega) n (by omega) hf hn)
      omega
    exact ih (fun i hi j hj => h i (by omega) j (by omega))

theorem same {x y : Nat} (hs : x%8=y%8 ∨ x%13=y%13)
    (hx : beat x) (hy : beat y) : x%104=y%104 := by
  unfold beat at *
  omega

theorem large (hd : g∣104) (hg : 8∣g ∨ 13∣g) (p : Nat) : occ g p≤g := by
  rw [fold_count hd]
  refine Nat.le_trans (Nat.mul_le_mul_left g ?_) (Nat.le_of_eq (Nat.mul_one g))
  apply unique_count
  intro i hi j hj ha hb
  have hs : (p+g*i)%8=(p+g*j)%8 ∨ (p+g*i)%13=(p+g*j)%13 := by
    rcases hg with ⟨k,rfl⟩|⟨k,rfl⟩
    · left;rw [Nat.mul_assoc,Nat.mul_assoc];omega
    right;rw [Nat.mul_assoc,Nat.mul_assoc];omega
  have he := same hs ((hit _).mp ha) ((hit _).mp hb)
  have hp : 0<g := Nat.pos_of_dvd_of_pos hd (by decide)
  have hx := Nat.mul_lt_mul_of_pos_left hi hp
  have hy := Nat.mul_lt_mul_of_pos_left hj hp
  rw [Nat.mul_div_cancel' hd] at hx hy
  exact Nat.eq_of_mul_eq_mul_left hp (show g*i=g*j by omega)

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.repeat_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.fold_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.unique_count
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.same
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.large
