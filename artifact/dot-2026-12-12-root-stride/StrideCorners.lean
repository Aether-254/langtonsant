import StrideSites

/-!
# Integer exterior costs at eight through twelve sites

Use the actual integer loss due to a two-site hue and the number
of full 60-query blocks for a three-site hue. These improve on
using only an affine interpolation, especially for short windows.
-/

namespace LangtonsAnt.RangePower.Root.Stride
open Phase
noncomputable section

def pairFee (n : Nat) := (4*(n/4)-22)/24
def extra (n : Nat) := pairFee n - n/60

variable {A : List Point} {C : Hue} {m n : Nat}

theorem fee_ge (n : Nat) : n/60 ≤ pairFee n := by
  unfold pairFee
  omega

theorem fee_late (hn : 72≤n) : 2*(n/60) ≤ pairFee n := by
  unfold pairFee
  omega

theorem charge (hc : scan 56 [] Profile.white=true)
    (hd : Duo.seek m 0 0 0 Profile.white=true) (hh : 2*(n/60)≤pairFee n)
    (he : ∀ z∈A, hue z=C) (s : State) :
    inside A s n + pairFee n + 2*extra n ≤ freq C s n + A.length*extra n := by
  have hv := class_floor C s n
  have ht : inside A s n≤freq C s n := Mouth.tally_mono he _ _
  by_cases hl : 4≤A.length
  · have := Nat.mul_le_mul_right (extra n) hl
    unfold extra at *
    omega
  by_cases hl' : A.length=3
  · have := losses hc (Nat.le_of_eq hl') he s n
    rw [hl']
    unfold extra
    omega
  have hw := list_bound (A:=2) (B:=1) (K:=19) (s:=s) (n:=n)
    (fun p => by simpa using Lines.line_eight s p n) A
  rcases A with _|⟨p,_|⟨q,_|⟨w,B⟩⟩⟩
  · rw [List.length_nil] at hw ⊢
    unfold extra pairFee
    omega
  · simp only [List.length_cons,List.length_nil] at hw ⊢
    unfold extra pairFee
    omega
  · have hx := Duo.HueClock.tight hd (he p (by simp)) (he q (by simp)) s n
    simp only [List.length_cons,List.length_nil]
    unfold extra pairFee
    omega
  · simp only [List.length_cons] at hl hl'
    omega

theorem budget (hc : scan 56 [] Profile.white=true)
    (hd : Duo.seek m 0 0 0 Profile.white=true) (hh : 2*(n/60)≤pairFee n)
    (A : List Point) (s : State) :
    4*pairFee n + 8*extra n ≤ outside A s n + A.length*extra n := by
  have h (C : Hue) := charge (C:=C) (A:=part C A) hc hd hh
    (fun z he => of_decide_eq_true (List.mem_filter.mp he).2) s
  have hs : inside A s n+4*pairFee n+8*extra n≤n+A.length*extra n := by
    have h₀ := h (false,false)
    have h₁ := h (false,true)
    have h₂ := h (true,false)
    have h₃ := h (true,true)
    have hu := sum_freq s n
    rw [←part_inside,←part_lengths]
    simp only [total,Nat.add_mul] at hu ⊢
    omega
  have := complement A s n
  omega

theorem interpolate (hc : scan 56 [] Profile.white=true)
    (hd : Duo.seek m 0 0 0 Profile.white=true)
    (ha : 8≤A.length) (hb : A.length≤12) (s : State) (n : Nat) :
    (12-A.length)*pairFee n + (A.length-8)*(n/60) ≤ outside A s n := by
  by_cases hh : 2*(n/60)≤pairFee n
  · have ht := budget hc hd hh A s
    have hg := fee_ge n
    have hw : A.length*(n/60) ≤ A.length*pairFee n := Nat.mul_le_mul_left _ hg
    have h₁ := Nat.mul_le_mul_right (pairFee n) hb
    have h₂ := Nat.mul_le_mul_right (n/60) ha
    unfold extra at ht
    simp only [Nat.mul_sub] at ht
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  · have hp := pressure hc (by decide : 0<3) (Nat.le_refl _) A s n
    change (16-A.length)*(n/60) ≤ _ at hp
    have ht := Nat.mul_le_mul_left (12-A.length)
      (Nat.le_of_lt (Nat.lt_of_not_ge hh))
    rw [←Nat.mul_assoc] at ht
    apply Nat.le_trans (Nat.add_le_add_right ht _)
    rw [←Nat.add_mul,show (12-A.length)*2+(A.length-8)=16-A.length by omega]
    exact hp

end
end LangtonsAnt.RangePower.Root.Stride
