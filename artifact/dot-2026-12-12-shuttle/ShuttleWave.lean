import ShuttleEdge

/-!
# Two-row extension and exact return clock

A moving tip of five rows deposits two ordinary transit rows.
After one excursion the tip has moved outward by two and the two
new rows again transit in both directions.
-/
namespace LangtonsAnt.Shuttle

def wake : Ray := fun k => mask (if k%2=0 then 9 else 23)

theorem wake_eq : wake = mask 9 ▻ mask 23 ▻ wake := by
  funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    change mask (if (k+2)%2=0 then 9 else 23) = mask (if k%2=0 then 9 else 23)
    rw [show (k+2)%2=k%2 by omega]

def stack : Nat → Ray
  | 0 => mask 10 ▻ mask 6 ▻ mask 17 ▻ wake
  | n+1 => mask 20 ▻ mask 12 ▻ stack n

variable {Y : Int} {v : Bool} {lo hi : Ray} {s : State} {n : Nat}

theorem first_ten (h0 : Edge v Y lo
    (mask 10 ▻ mask 6 ▻ hi) true 2 s) :
    ∃ t, Walk s t 10 ∧ Edge v (Y+1)
      (mask 18 ▻ lo) (mask 18 ▻ hi) true 3 t := by
  obtain ⟨s1,w1,h1⟩ := h0.rise (j:=3) (r':=mask 6) (by decide +kernel)
  obtain ⟨s2,w2,h2⟩ := h1.turnDown (j:=4) (r':=mask 30) (by decide +kernel)
  obtain ⟨s3,w3,h3⟩ := h2.turnUp (j:=3) (r':=mask 30) (by decide +kernel)
  obtain ⟨s4,w4,h4⟩ := h3.turnDown (j:=2) (r':=mask 18) (by decide +kernel)
  obtain ⟨s5,w5,h5⟩ := h4.turnUp (j:=3) (r':=mask 18) (by decide +kernel)
  have z2 : Walk s s2 4 := Walk.join w1 w2
  have z3 : Walk s s3 6 := Walk.join z2 w3
  have z4 : Walk s s4 8 := Walk.join z3 w4
  have z5 : Walk s s5 10 := Walk.join z4 w5
  exact ⟨s5,z5,h5.at_height (by omega)⟩

theorem crest (h5 : Edge v (Y+1) (mask 18 ▻ lo)
    (mask 18 ▻ mask 17 ▻ mask 9 ▻ mask 23 ▻ hi) true 3 s) :
    ∃ t, Walk s t 8 ∧ Edge v (Y+4)
      (mask 5 ▻ mask 9 ▻ mask 10 ▻ mask 18 ▻ lo) (mask 17 ▻ hi) false 1 t := by
  obtain ⟨s6,w6,h6⟩ := h5.rise (j:=4) (r':=mask 10) (by decide +kernel)
  obtain ⟨s7,w7,h7⟩ := h6.rise (j:=3) (r':=mask 9) (by decide +kernel)
  obtain ⟨s8,w8,h8⟩ := h7.rise (j:=2) (r':=mask 5) (by decide +kernel)
  obtain ⟨s9,w9,h9⟩ := h8.turnDown (j:=1) (r':=mask 17) (by decide +kernel)
  have z7 : Walk s s7 4 := Walk.join w6 w7
  have z8 : Walk s s8 6 := Walk.join z7 w8
  have z9 : Walk s s9 8 := Walk.join z8 w9
  exact ⟨s9,z9,h9.at_height (by omega)⟩

theorem unwind (h9 : Edge v (Y+4)
    (mask 5 ▻ mask 9 ▻ mask 10 ▻ mask 18 ▻ lo) hi false 1 s) :
    ∃ t, Walk s t 8 ∧ Edge v Y lo
      (mask 20 ▻ mask 12 ▻ mask 10 ▻ mask 6 ▻ hi) false 1 t := by
  obtain ⟨s10,w10,h10⟩ := h9.fall (j:=0) (r':=mask 6) (by decide +kernel)
  obtain ⟨s11,w11,h11⟩ := h10.fall (j:=1) (r':=mask 10) (by decide +kernel)
  obtain ⟨s12,w12,h12⟩ := h11.fall (j:=2) (r':=mask 12) (by decide +kernel)
  obtain ⟨s13,w13,h13⟩ := h12.fall (j:=1) (r':=mask 20) (by decide +kernel)
  have z11 : Walk s s11 4 := Walk.join w10 w11
  have z12 : Walk s s12 6 := Walk.join z11 w12
  have z13 : Walk s s13 8 := Walk.join z12 w13
  exact ⟨s13,z13,h13.at_height (by omega)⟩

theorem tip (h0 : Edge v Y lo
    (mask 10 ▻ mask 6 ▻ mask 17 ▻ mask 9 ▻ mask 23 ▻ hi) true 2 s) :
    ∃ t, Walk s t 26 ∧ Edge v Y lo
      (mask 20 ▻ mask 12 ▻ mask 10 ▻ mask 6 ▻ mask 17 ▻ hi) false 1 t := by
  obtain ⟨s1,w1,h1⟩ := first_ten h0
  obtain ⟨s2,w2,h2⟩ := crest h1
  obtain ⟨s3,w3,h3⟩ := unwind h2
  have hw := Walk.join (Walk.join w1 w2) w3
  rw [show 10+8+8=26 by decide] at hw
  exact ⟨s3,hw,h3⟩

theorem pulse (h : Edge v Y lo (stack n) true 2 s) :
    ∃ t, Walk s t (26+8*n) ∧ Edge v Y lo (stack (n+1)) false 1 t := by
  induction n generalizing Y lo s with
  | zero =>
    rw [stack,wake_eq] at h
    rw [show 26+8*0=26 by decide]
    exact tip h
  | succ n ih =>
    rw [stack] at h
    obtain ⟨s1,w1,h1⟩ := h.rise (j:=1) (r':=mask 18) (by decide +kernel)
    obtain ⟨s2,w2,h2⟩ := h1.rise (j:=2) (r':=mask 10) (by decide +kernel)
    obtain ⟨s3,w3,h3⟩ := ih h2
    obtain ⟨s4,w4,h4⟩ := h3.fall (j:=2) (r':=mask 12) (by decide +kernel)
    obtain ⟨s5,w5,h5⟩ := h4.fall (j:=1) (r':=mask 20) (by decide +kernel)
    refine ⟨s5,?_,h5.at_height (by omega)⟩
    rw [show 26+8*(n+1) = 2+2+(26+8*n)+2+2 by omega]
    exact (((w1.join w2).join w3).join w4).join w5

/-- Opposite copies of the stack, separated by one transit row. -/
def Balanced (n : Nat) (s : State) :=
  Edge false 0 (invert (mask 4 ▻ stack n)) (stack n) true 2 s

theorem lap (h : Balanced n s) :
    ∃ t, Walk s t (56+16*n) ∧ Balanced (n+1) t := by
  unfold Balanced at h ⊢
  obtain ⟨s1,w1,h1⟩ := pulse h
  have hr := h1.reverse
  rw [invert_twice] at hr
  have hr' : Edge true 0 (invert (stack (n+1))) (mask 4 ▻ stack n) true 1 s1 := hr
  obtain ⟨s2,w2,h2⟩ := hr'.rise (j:=2) (r':=mask 2) (by decide +kernel)
  obtain ⟨s3,w3,h3⟩ := pulse h2
  obtain ⟨s4,w4,h4⟩ := h3.fall (j:=2) (r':=mask 4) (by decide +kernel)
  have he := (h4.at_height (Z:=0) (by decide)).reverse
  rw [invert_twice] at he
  refine ⟨s4,?_,he⟩
  rw [show 56+16*n = 26+8*n+2+(26+8*n)+2 by omega]
  exact ((w1.join w2).join w3).join w4

def epoch (n : Nat) := 8*n*n + 48*n

theorem epoch_succ (n : Nat) : epoch (n+1) = epoch n + (56+16*n) := by
  simp only [epoch,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

end LangtonsAnt.Shuttle
