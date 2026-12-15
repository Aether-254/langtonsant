import StrideColor
import DuoPhase

/-!
# Exterior times from a deficient parity class

Every block of 5m samples in a fixed hue needs more than m distinct
sites for m=1,2,3. Count complete groups, including those fitting
inside the two ambient fringes. For fewer than three sites, combine
with the affine pair estimate.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
noncomputable section

variable {A : List Point} {C : Hue} {m : Nat}

private theorem tally_map (F : Point → Prop) (s : State) (n : Nat) :
    Cone.count ((List.range n).map (fun i => (run s i).pos)) F=Mouth.tally F s n := by
  rw [Cone.count,List.filter_map,List.length_map]
  rfl

theorem loss (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (ha : A.length≤m) (he : ∀ z∈A, hue z=C) (s : State) :
    inside A s (20*m)+1≤freq C s (20*m) := by
  have ht : ¬Marked C A s (20*m) :=
    fun h => Nat.lt_irrefl _ (marked_upper hc hm hu ha h)
  simp only [Marked,Classical.not_forall] at ht
  obtain ⟨i,hi,hh,hn⟩ := ht
  have hp : (run s i).pos∈(List.range (20*m)).map (fun j => (run s j).pos) :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩
  have hx := Cone.cost (P:=fun z => z∈A) (R:=fun z => hue z=C) hp hh hn he
  rw [tally_map,tally_map] at hx
  exact hx

theorem losses_exact (hc : scan 56 [] Profile.white=true)
    (hm : 0<m) (hu : m≤3) (ha : A.length≤m) (he : ∀ z∈A, hue z=C)
    (s : State) (n : Nat) :
    inside A s n + freq C s n/(5*m) ≤ freq C s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have hx := loss hc hm hu ha he s
    have hf : freq C s (20*m)=5*m := by
      have := class_cap C s (20*m)
      have := class_floor C s (20*m)
      omega
    by_cases hn : 20*m≤n
    · have ht := ih (n-20*m) (by omega) (run s (20*m))
      have h₁ := Adaptive.split A s (20*m) (n-20*m)
      have h₂ := Duo.HueClock.freq_add C s (20*m) (n-20*m)
      rw [Nat.add_sub_of_le hn] at h₁ h₂
      rw [h₂,hf,Nat.div_eq_sub_div (by omega : 0<5*m) (by omega),Nat.add_sub_cancel_left]
      omega
    · have hh := class_cap C s n
      by_cases hl : freq C s n < 5*m
      · rw [Nat.div_eq_of_lt hl,Nat.add_zero]
        exact Mouth.tally_mono he _ _
      have hs := Adaptive.split A s n (20*m-n)
      rw [Nat.add_sub_of_le (by omega : n≤20*m)] at hs
      rw [show freq C s n=5*m by omega,Nat.div_self (by omega : 0<5*m)]
      omega

theorem losses (hc : scan 56 [] Profile.white=true)
    (ha : A.length≤3) (he : ∀ z∈A, hue z=C) (s : State) (n : Nat) :
    inside A s n+n/60≤freq C s n := by
  have := losses_exact hc (by decide : 0<3) (Nat.le_refl _) ha he s n
  have := class_floor C s n
  omega

theorem combined (hc : scan 56 [] Profile.white=true)
    (hd : Duo.seek m 0 0 0 Profile.white=true)
    (he : ∀ z∈A, hue z=C) (s : State) (n : Nat) :
    120*inside A s n+11*(n-59) ≤ 120*freq C s n + 3*A.length*(n-59) := by
  have ht : inside A s n≤freq C s n := Mouth.tally_mono he _ _
  by_cases hl : 4≤A.length
  · have := Nat.mul_le_mul_right (n-59) (show 11≤3*A.length by omega)
    omega
  by_cases hh : A.length=3
  · have := losses hc (Nat.le_of_eq hh) he s n
    rw [hh]
    omega
  have hu := Duo.HueClock.charge hd he s n
  unfold Duo.HueClock.unit at hu
  rcases (show A.length=0 ∨ A.length=1 ∨ A.length=2 by omega) with hf|hf|hf <;>
    rw [hf] at hu ⊢ <;> omega

theorem slope (hc : scan 56 [] Profile.white=true)
    (hd : Duo.seek m 0 0 0 Profile.white=true) (A : List Point) (s : State) (n : Nat) :
    (44-3*A.length)*(n-59)≤120*outside A s n := by
  have h (C : Hue) := combined (C:=C) (A:=part C A) hc hd
    (fun z he => of_decide_eq_true (List.mem_filter.mp he).2) s n
  have hs : 120*inside A s n+44*(n-59)≤120*n+3*A.length*(n-59) := by
    have h₀ := h (false,false)
    have h₁ := h (false,true)
    have h₂ := h (true,false)
    have h₃ := h (true,true)
    have hu := congrArg (fun v => 120*v) (sum_freq s n)
    rw [←part_inside,←part_lengths]
    simp only [total,Nat.mul_add,Nat.add_mul] at hu ⊢
    omega
  have ht := congrArg (fun v => 120*v) (complement A s n)
  rw [Nat.mul_add] at ht
  rw [Nat.sub_mul]
  omega

end
end LangtonsAnt.RangePower.Root.Stride
