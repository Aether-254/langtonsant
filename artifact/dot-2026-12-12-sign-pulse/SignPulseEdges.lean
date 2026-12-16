import SignPulseTime

/-!
# The deadline derivative

At phase i the next absolute deadline minus the present one is
1+lag(i+1)−lag(i). The transition from 103 back to phase 0 is
included. There are only seven nonzero edges.
-/

namespace LangtonsAnt.SignTrace.Pulse
open Delta (EndAt)

def jump (n : Nat) : Int := 1+(lag (n+1):Int)-lag n

def code (i : Nat) : Int :=
  if i=10 then -1 else if i=32 then 100
  else if i=14 ∨ i=15 ∨ i=24 ∨ i=33 ∨ i=34 then 1 else 0

def phases (d : Int) := (List.range 104).filter fun i => jump i == d

theorem periodic (n : Nat) : lag (n+104)=lag n := by
  rw [lag,lag,show (n+104)%104=n%104 by omega]

theorem jump_mod (n : Nat) : jump n=jump (n%104) := by
  unfold jump lag
  rw [Nat.mod_mod,show (n%104+1)%104=(n+1)%104 by omega]

theorem chart_jump : ∀ i : Fin 104, jump i.val=code i.val := by decide +kernel

theorem formula (n : Nat) : jump n=code (n%104) := by
  rw [jump_mod]
  exact chart_jump ⟨_,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4000 in
theorem histogram :
    phases (-1)=[10] ∧ phases 100=[32] ∧ phases 1=[14,15,24,33,34] ∧
    (phases 0).length=97 := by decide +kernel

theorem edges (n : Nat) :
    (jump n=100 ↔ n%104=32) ∧ (jump n= -1 ↔ n%104=10) ∧
    (jump n=1 ↔ n%104=14 ∨ n%104=15 ∨ n%104=24 ∨ n%104=33 ∨ n%104=34) := by
  rw [formula,code]
  split
  · omega
  split
  · omega
  split <;> omega

theorem range_lag (n : Nat) : 153≤lag n ∧ lag n≤252 ∧ lag n≠172 := by
  rw [lag,cut]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

variable {s : State} {U D E : Nat} {v : Point}

theorem measured (h : StandardHighwayFrom s U v) (n : Nat)
    (hd : EndAt s (U+n) D) (he : EndAt s (U+n+1) E) :
    (E:Int)-D=code (n%104) := by
  have h₀ := Delta.unique hd (time h n)
  rw [Nat.add_assoc] at he
  have h₁ := Delta.unique he (time h (n+1))
  rw [←formula,jump]
  omega

end LangtonsAnt.SignTrace.Pulse
