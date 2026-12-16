import TipSaturation

/-!
# A finite test for perpetual odd record spacing on the tested orbit
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {v : View} {m q n t : Nat}

theorem matching (p : v.Gaps t q n) (hq : 0<q) {i : Nat} (hi : i≤q*n) :
    v.front (t+i) ↔ i%q=0 := by
  have hx := Nat.div_add_mod i q
  have hp : i/q≤n := by
    apply Nat.le_of_not_gt
    intro hd
    have hu := Nat.mul_lt_mul_of_pos_left hd hq
    omega
  constructor
  · intro h
    by_cases he : i%q=0
    · exact he
    have hc : i/q<n := by
      by_cases ha : i/q=n
      · rw [ha] at hx
        omega
      omega
    have hv := Nat.mod_lt i hq
    exact (p.2 (i/q) hc (i%q-1) (by omega) (by
      rw [show t+q*(i/q)+1+(i%q-1)=t+i by omega];exact h)).elim
  intro he
  rw [show t+i=t+q*(i/q) by omega]
  exact p.1 _ hp

theorem Train.prefix (h : Train v t q) (n : Nat) : v.Gaps t q n := by
  constructor
  · exact fun i _ => (h _).mpr (Nat.mul_mod_right q i)
  intro i _ j hj hf
  have hp := (h (q*i+(1+j))).mp (by
    rw [←Nat.add_assoc,←Nat.add_assoc];exact hf)
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hp
  omega

/-- A few more gaps include a saturated period *after* the first
translating block. This counts gaps, not marks or elapsed ticks. -/
def horizon (m : Nat) := 2*delay m + (4*cap m+2)

theorem extension (p : v.Gaps t (delay m) (horizon m)) (hd : Drifts m v.s t) :
    Train v t (delay m) := by
  obtain ⟨j,k,hk,hu,hj,w,hx,hy,hh⟩ := hd
  let b := j+2*k+1
  have hb : b+2*k≤horizon m := by unfold b horizon;unfold span at hj;omega
  have hq : 0<delay m := by unfold delay;omega
  have ht : t+delay m*j+1+delay m*(2*k) ≤ t+delay m*b := by
    unfold b
    rw [Nat.mul_succ,Nat.mul_add]
    omega
  have hi : ∀ i<2*k, v.front (t+delay m*b+delay m*i) := by
    intro i h
    rw [Nat.add_assoc,←Nat.mul_add]
    exact p.1 _ (by omega)
  have hf := saturated hh hq (by omega) (by omega) ht hi
  intro i
  by_cases hc : i<delay m*b
  · exact matching p hq (Nat.le_trans (Nat.le_of_lt hc)
      (Nat.mul_le_mul_left _ (by omega)))
  have he := hf (i-delay m*b)
  rw [Nat.add_assoc,Nat.add_sub_of_le (by omega)] at he
  have hx : i%delay m=(i-delay m*b)%delay m := by
    rw [←Nat.mul_add_mod (delay m) b (i-delay m*b),Nat.add_sub_of_le (by omega)]
  rwa [hx]

theorem perpetual (hm : 0<m) (hl : v.Legit) :
    v.Gaps t (delay m) (horizon m) ↔ Train v t (delay m) := by
  constructor
  · intro p
    exact extension p (forced hm hl (by change 2*cap m≤4*cap m;omega) p)
  exact fun h => h.prefix _

/-- Original trajectory, both drift magnitudes, start and period all explicit.
The prefix ends at departure tick t + delay m * horizon m, inclusive. -/
theorem certificate (hm : 0<m) (hl : v.Legit)
    (p : v.Gaps t (delay m) (horizon m)) :
    (∀ i, v.front (t+i) ↔ i%delay m=0) ∧
      ∃ j k : Nat, 0<k ∧ k≤cap m ∧ j+2*k<span m ∧
        ∃ w : Point, w.1.natAbs=k ∧ w.2.natAbs=k ∧
          HighwayFrom v.s (t+delay m*j+1) (delay m*(2*k)) w := by
  have hd := forced hm hl (by change 2*cap m≤4*cap m;omega) p
  exact ⟨extension p hd,hd⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.matching
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Train.prefix
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.extension
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.perpetual
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.certificate
