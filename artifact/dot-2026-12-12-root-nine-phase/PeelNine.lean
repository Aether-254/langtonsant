import PhaseNine
import PeelTime

/-!
# Improved point-deletion bounds with the 11/100 line

The direct parity estimate handles up to eleven sites. Above this
threshold we lose a factor of three for every additional pair.
-/

namespace LangtonsAnt.RangePower.Root.Peel
open Phase (outside)

variable {xs : List Point} {k : Nat}

theorem ten_core (h : xs.length ≤ 10+2*k) (s : State) (n : Nat) :
    6*n ≤ 100*(3^k*(outside xs s n+4))+970 := by
  obtain ⟨ys,_,hl,he⟩ := peel xs k
  have hb := Phase.improved_ten (xs:=ys) (by omega) s n
  have hv := he s n
  omega

theorem eleven_core (h : xs.length ≤ 11+2*k) (s : State) (n : Nat) :
    3*n ≤ 100*(3^k*(outside xs s n+4))+285 := by
  obtain ⟨ys,_,hl,he⟩ := peel xs k
  have hb := Phase.improved_eleven (xs:=ys) (by omega) s n
  have hv := he s n
  omega

theorem twelve (h : xs.length ≤ 12) (s : State) (n : Nat) :
    2*n ≤ 100*outside xs s n+723 := by
  have := ten_core (k:=1) h s n
  omega

theorem thirteen (h : xs.length ≤ 13) (s : State) (n : Nat) :
    n ≤ 100*outside xs s n+495 := by
  have := eleven_core (k:=1) h s n
  omega

theorem offset_even (h : xs.length ≤ 12+2*k) (s : State) (n : Nat) :
    2*n ≤ 100*(3^k*(outside xs s n+4))+323 := by
  have he := ten_core (k:=k+1) (xs:=xs) (by omega) s n
  rw [Nat.pow_succ, Nat.mul_right_comm] at he
  omega

theorem offset_odd (h : xs.length ≤ 13+2*k) (s : State) (n : Nat) :
    n ≤ 100*(3^k*(outside xs s n+4))+95 := by
  have he := eleven_core (k:=k+1) (xs:=xs) (by omega) s n
  rw [Nat.pow_succ, Nat.mul_right_comm] at he
  omega

end LangtonsAnt.RangePower.Root.Peel
