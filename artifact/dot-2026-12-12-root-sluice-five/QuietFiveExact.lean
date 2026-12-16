import QuietFiveBit

/-!
# Exact Hamming reconstruction through a five-transition gap

The correction depends only on the head at the earlier center
and the two endpoint difference sets. The uncorrected pair
profile additionally uses both heads and the known hue clock.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RangePower.Root.Phase (Hue hue part total part_lengths)
open RankUnion (load mass envelope book origin)
open XorArea (support)
noncomputable section

def extra (p : Point) (xs ys : List Point) :=
  if p∉xs ∧ (part (hue p) xs).length=(part (hue p) ys).length then 1 else 0

def corrected (s : State) (a z i : Nat) :=
  envelope s (book s [a,z]) i+
    (if z=a+5 ∧ a<i ∧ i<z then extra (run s a).pos (support s a) (support s z) else 0)

variable {s t : State} {a z i : Nat}

theorem interior_sum (s : State) (ha : a<i) (hz : i<a+5) :
    (support s i).length=envelope s (samples s a) i+fee s a := by
  have h₁ := corrected_hue s (false,false) ha hz
  have h₂ := corrected_hue s (false,true) ha hz
  have h₃ := corrected_hue s (true,false) ha hz
  have h₄ := corrected_hue s (true,true) ha hz
  obtain ⟨b,c,hh⟩ : ∃ b c, tone s a=(b,c) := ⟨_,_,rfl⟩
  rw [←part_lengths]
  change total (fun C => mass s C i)=envelope s (samples s a) i+fee s a
  cases b <;> cases c <;>
    simp [total,envelope,hh] at h₁ h₂ h₃ h₄ ⊢ <;> omega

theorem inside_iff (s : State) (ha : a<i) (hz : i<a+5) :
    envelope s (samples s a) i<(support s i).length ↔ Missing s a := by
  have hh := interior_sum s ha hz
  have := binary s a
  rw [←criterion]
  omega

theorem exact_five (s : State) (ha : a≤i) (hz : i≤a+5) :
    corrected s a (a+5) i=(support s i).length := by
  unfold corrected
  by_cases hm : a<i ∧ i<a+5
  · rw [ite_eq_left ⟨rfl,hm⟩]
    exact (interior_sum s hm.1 hm.2).symm
  rw [ite_eq_right (by omega : ¬(a+5=a+5 ∧ a<i ∧ i<a+5)),Nat.add_zero]
  rcases (show i=a ∨ i=a+5 by omega) with he|he <;> subst i
  · exact RankUnion.reconstruct s (by simp : a∈[a,a+5]) (by simp : a∈[a,a+5])
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  exact RankUnion.reconstruct s (by simp : a+5∈[a,a+5]) (by simp : a+5∈[a,a+5])
    (Nat.le_refl _) (Nat.le_refl _) (by omega)

theorem through_five (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+5) :
    corrected s a z i=(support s i).length := by
  by_cases he : z=a+5
  · subst z
    exact exact_five s ha hz
  rw [corrected,ite_eq_right (by omega : ¬(z=a+5 ∧ a<i ∧ i<z)),Nat.add_zero]
  exact RankUnion.reconstruct s (by simp : a∈[a,z]) (by simp : z∈[a,z]) ha hz (by omega)

theorem determined (h : origin s=origin t)
    (ha : (run s a).pos=(run t a).pos) (hz : (run s z).pos=(run t z).pos)
    (hs : support s a=support t a) (ht : support s z=support t z) :
    corrected s a z=corrected t a z := by
  have he : book s [a,z]=book t [a,z] := by
    simp [book,RankUnion.snapshot,hs,ht]
  have hp : ∀ e∈book t [a,z], (run s e.time).pos=(run t e.time).pos := by
    intro e hh
    simp [book] at hh
    rcases hh with rfl|rfl
    · exact ha
    exact hz
  funext j
  simp only [corrected,he,RankUnion.determined h hp,ha,hs,ht]

end
end LangtonsAnt.BlackCountBound.Sluice.RankFive
