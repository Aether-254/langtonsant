import BookWitness
import PeelLists

/-!
# Explicit rates for larger patches by pair removal

Before peeling, the sharp zero-exterior offsets are 47 and 55
at seventeen and eighteen sites. Peeling two entries pays the
existing factor three; the discarded list may contain repetitions.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook
open Phase (outside)

variable {A : List Point} {m k : Nat}

theorem line (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (s : State) (n : Nat) :
    gain m*n≤width m*outside A s n+offset m (gain m) (width m) :=
  pay hc hm (Nat.le_of_eq (Nat.mul_comm _ _)) (price_iff.mpr (Nat.le_refl _)) ha s n

theorem odd_peel (hc : Verified) (ha : A.length≤17+2*k) (s : State) (n : Nat) :
    n+65≤28*(3^k*(outside A s n+4)) := by
  obtain ⟨B,_,hl,he⟩ := Peel.peel A k
  have ht := line hc (by decide : 17≤18) (A:=B) (by omega) s n
  change 2*n≤56*outside B s n+94 at ht
  have := he s n
  omega

theorem even_peel (hc : Verified) (ha : A.length≤18+2*k) (s : State) (n : Nat) :
    n+169≤56*(3^k*(outside A s n+4)) := by
  obtain ⟨B,_,hl,he⟩ := Peel.peel A k
  have ht := line hc (Nat.le_refl 18) (A:=B) (by omega) s n
  change 1*n≤56*outside B s n+55 at ht
  have := he s n
  omega

end LangtonsAnt.RangePower.Root.TraceBook
