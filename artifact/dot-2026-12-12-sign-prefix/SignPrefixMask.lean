import SignPrefixDecoder

/-!
# Integrating the displayed mask and evaluating the alias

Only integer arithmetic on the two certified masks is needed here.
Every earlier count is also recovered by masking off higher bits.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open BlackCountBound.Sluice.HueMarks (cost)

def total : Nat → Nat → Int
  | 0,_ => 0
  | n+1,x => total n (x%2^n) + if x<2^n then 1 else -1

variable {n m : Nat} {H : Nat → Nat} {s : State} {U : Nat} {v : Point}

theorem low (H : Nat → Nat) (n : Nat) :
    key H (n+1)%2^n=key H n ∧ (key H (n+1)<2^n ↔ ¬down H n) := by
  have ha := range (down H) n
  unfold key
  rw [pack]
  cases down H n <;> simp [Nat.mod_eq_of_lt ha,ha]

theorem mask (H : Nat → Nat) (hm : m≤n) : key H n%2^m=key H m := by
  induction hm with
  | refl => exact Nat.mod_eq_of_lt (range _ _)
  | @step n h ih =>
    have hd : 2^m ∣ 2^n := Nat.pow_dvd_pow 2 h
    rw [←Nat.mod_mod_of_dvd _ hd,(low H n).1,ih]

theorem integrated (hh : Walk H n) (hm : m≤n) : (H m:Int)=total m (key H m) := by
  induction m with
  | zero => simp [hh.1,total]
  | succ m ih =>
    have hw := hh.2 m (List.mem_range.mpr (by omega))
    rw [total,(low H m).1,←ih (by omega)]
    have ht := (low H m).2
    rw [down,decide_eq_true_eq] at ht
    split <;> omega

theorem restore (hh : Walk H n) (hm : m≤n) : (H m:Int)=total m (key H n%2^m) := by
  rw [mask H hm,integrated hh hm]

theorem endpoints (hs : StandardHighwayFrom s U v) :
    cost (run s (U+18)) 23=13 ∧ cost (run s (U+33)) 23=13 ∧
    cost (run s (U+18)) 24=12 ∧ cost (run s (U+33)) 24=14 := by
  obtain ⟨he,ha,hb⟩ := alias hs
  have h₀ := restore (steps (run s (U+18)) 24) (by decide : 23≤24)
  have h₁ := integrated (steps (run s (U+18)) 24) (Nat.le_refl _)
  have h₂ := integrated (steps (run s (U+33)) 24) (Nat.le_refl _)
  rw [ha,show total 23 (0x842580%2^23)=13 by rfl] at h₀
  rw [ha,show total 24 0x842580=12 by rfl] at h₁
  rw [hb,show total 24 0x42580=14 by rfl] at h₂
  have := he 23 (by decide)
  omega

end LangtonsAnt.SignTrace.Pulse.Prefix
