import DuoHue

/-!
# Temporal escape using the two-site tariff within each hue

For a list of length m in a window with n queries there are E
queries outside the list. Every deficient hue pays a positive
amount per missing slot once the window exceeds 48 queries.
-/

namespace LangtonsAnt.RangePower.Root.Duo.HueClock
open Phase
noncomputable section

variable {m : Nat} {A : List Point} {C : Hue}

def unit (n : Nat) := 4*(n/4)-45

theorem charge (hc : seek m 0 0 0 Profile.white=true)
    (ha : ∀ z∈A, hue z=C) (s : State) (n : Nat) :
    24*inside A s n+3*unit n ≤ 24*freq C s n+A.length*unit n := by
  have hv := class_floor C s n
  have ht : inside A s n≤freq C s n := Mouth.tally_mono ha _ _
  by_cases hl : 3≤A.length
  · have := Nat.mul_le_mul_right (unit n) hl
    omega
  have hh := list_bound (A:=2) (B:=1) (K:=19) (s:=s) (n:=n)
    (fun p => by simpa using Lines.line_eight s p n) A
  rcases A with _|⟨p,_|⟨q,_|⟨w,B⟩⟩⟩
  · rw [List.length_nil] at hh ⊢
    unfold unit
    omega
  · simp only [List.length_cons,List.length_nil] at hh ⊢
    unfold unit
    omega
  · have hx := tight hc (ha p (by simp)) (ha q (by simp)) s n
    simp only [List.length_cons,List.length_nil]
    unfold unit
    omega
  · simp at hl

theorem floor_of (hc : seek m 0 0 0 Profile.white=true)
    (A : List Point) (s : State) (n : Nat) :
    (12-A.length)*unit n≤24*outside A s n := by
  have h (C : Hue) := charge (C:=C) (A:=part C A) hc
    (fun z he => of_decide_eq_true (List.mem_filter.mp he).2) s n
  have hs : 24*inside A s n+12*unit n≤24*n+A.length*unit n := by
    have h₀ := h (false,false)
    have h₁ := h (false,true)
    have h₂ := h (true,false)
    have h₃ := h (true,true)
    have hu := congrArg (fun v => 24*v) (sum_freq s n)
    rw [←part_inside,←part_lengths]
    simp only [total,Nat.mul_add,Nat.add_mul] at hu ⊢
    omega
  have ht := congrArg (fun v => 24*v) (complement A s n)
  rw [Nat.mul_add] at ht
  rw [Nat.sub_mul]
  omega

theorem escape_of (hc : seek m 0 0 0 Profile.white=true)
    (A : List Point) (s : State) (n : Nat) :
    (12-A.length)*(n-48)≤24*outside A s n :=
  Nat.le_trans (Nat.mul_le_mul_left _ (show n-48≤unit n by unfold unit;omega))
    (floor_of hc A s n)

end
end LangtonsAnt.RangePower.Root.Duo.HueClock
