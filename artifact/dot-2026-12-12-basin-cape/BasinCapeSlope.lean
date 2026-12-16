import BasinCapePrevious

/-!
# The endpoint cost is ten

For a drop of three at the very first step, the apparent greatest
height on the left has the wrong checkerboard tag to be an upper
corner. This saves one unit. At distance two, the occupied point
at signed height y+3 already suffices for the cost ten.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

def Slope (s : State) (q : Bool) (A : Int) : Prop :=
  ∀ ⦃x y z t⦄, A≤x → x≤t → At s q x y → At s q t z → x+y≤t+z+10

variable {s : State} {A x y z t : Int} {q : Bool}

theorem first_step (ht : Thin s 9) (hs : s.pos.1<t-1) (hc : Clear s (t-1))
    (hy : At s q (t-1) y) (hz : At s q t z) (h : At s q (t-1) (z+3))
    (hm : ∀ a, At s q t a → z≤a) : y≤z+11 := by
  have hh : y≤z+12 := by have := ht.signed h hy;omega
  apply Int.le_of_not_gt
  intro hf
  have hx : Mark s q (t-1) y := by
    apply marked hy hs hc
    right
    rw [show t-1+1=t by omega]
    exact ⟨fun h' => by have := ht.signed h h';omega,
      fun h' => by have := ht.signed hz h';omega⟩
  have hu : Mark s q t z := by
    apply marked hz (by omega) (fun a ha => hc _ (by omega))
    exact .inl ⟨fun h' => by have := hm _ h';omega,
      fun h' => by have := ht.signed h' hy;omega⟩
  cases q <;> simp [Mark,sign] at hx hu <;> omega

theorem Lift.slope (l : Lift s q A) (ht : Thin s 9) (hs : s.pos.1<A) (hc : Clear s A) :
    Slope s q (A+1) := by
  intro x y z t hx hu hy hz
  generalize he : (t-x).toNat=n
  induction n using Nat.strongRecOn generalizing t z with
  | ind n ih =>
    by_cases h : x=t
    · subst t;have := ht.signed hz hy;omega
    obtain ⟨b,hb,hz',hm⟩ := ht.low (w:=9) hz
    have restore (c w) (hx' : x≤c) (hc' : c<t) (ha : At s q c w) (hd : c+w≤t+b) :
        x+y≤t+z+10 := by
      have := ih (c-x).toNat (by omega) hx' ha rfl
      omega
    have hp := l.previous (by omega : A≤t) (by omega) (fun p h => hc _ (by omega)) hb hm
    rcases hp with ⟨a,ha,ha'⟩|⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
    · exact restore _ _ (by omega) (by omega) ha (by omega)
    · by_cases h' : x=t-1
      · rw [h'] at hy;have := ht.signed h₁ hy;omega
      exact restore _ _ (by omega) (by omega) h₂ (by omega)
    by_cases h' : x=t-1
    · rw [h'] at hy
      have := first_step ht (by omega) (fun p h => hc _ (by omega)) hy hb h₁ hm
      omega
    by_cases h'' : x=t-2
    · rw [h''] at hy;have := ht.signed h₂ hy;omega
    rcases h₃ with h₃|h₃ <;>
      exact restore _ _ (by omega) (by omega) h₃ (by omega)

end LangtonsAnt.Basin.Cape
