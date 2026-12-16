import QuietEdgeSpread

/-!
# Transferring lower bounds, but not equality, to Hamming observations

The two boundary heights belong to the certified profile, not
to the actual Hamming history. The reference is time zero and
the sites counted are fixed by snapshot n.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RankArea (cost volume hamming)
open XorArea (support)
open HueArea (count)
open Tubes (area)

variable {s : State} {n : Nat} {xs : List Point}

theorem observable (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    let u := early s n xs
    let v := late s n xs
    xs.length*(xs.length+1)+2*(u*u)≤2*area (count s xs) 0 (n+1) ∧
    xs.length*xs.length+2*(v*v)≤2*area (count s xs) (n+1) (2*n+3)+xs.length ∧
    xs.length*xs.length+u*u+v*v≤volume s n xs := by
  have he := (early_account hd hb).1
  have hl := (late_account hd hb).1
  have hp := prior hd hb
  have hf := later hd hb
  have ha := (RankClip.prefix_only hd hb).1
  have hz := (RankClip.future_only hd hb).1
  have ht := Nat.le_trans (surround hd hb).1 (RankArea.four hd hb)
  dsimp only
  exact ⟨by omega,by omega,ht⟩

theorem full (s : State) (n : Nat) :
    let xs := support s n
    let u := early s n xs
    let v := late s n xs
    xs.length*xs.length+u*u+v*v≤hamming s n := by
  have hd := XorArea.nodup s n
  have hb : ∀ p∈support s n, s.board p≠(run s n).board p :=
    fun _ hp => XorArea.support_mem.mp hp
  exact Nat.le_trans (surround hd hb).1 (RankArea.global_bill s n)

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
