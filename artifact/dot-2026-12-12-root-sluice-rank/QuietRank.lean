import QuietRankSample

/-!
# A spatial rank bill below finite-time Hamming area

At n freeze any subset of differences from the initial board.
The spatial bill at n times four is a lower bound on the sum
of Hamming distances on just those sites at times 0,…,2n+2.
In particular this applies to the full difference set, without
assuming the initial board finite.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open RangePower.Root.Phase (Hue hue part)
open HueArea (energy count)
open XorArea (support support_mem nodup)
open Tubes (area)
noncomputable section

def hamming (s : State) (n : Nat) :=
  area (fun i => (support s i).length) 0 (2*n+3)

variable {s : State} {xs : List Point} {n B : Nat}

theorem local_bill (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs≤volume s n xs ∧ volume s n xs≤hamming s n := by
  refine ⟨four hd hb,Tubes.compare ?_ _ _⟩
  intro i
  have hu : (HueArea.changes s xs i).Nodup := hd.filter _
  exact hu.length_le_of_subset (fun {_} hp => support_mem.mpr (HueArea.member.mp hp).2)

theorem global_bill (s : State) (n : Nat) :
    4*cost s n (support s n) ≤ hamming s n := by
  have hh := local_bill (nodup s n) (s:=s) (n:=n) (fun _ hp => support_mem.mp hp)
  exact Nat.le_trans hh.1 hh.2

theorem projection (s : State) (n : Nat) (d : Hue → Nat) :
    let xs := support s n
    4*max (moment s n xs) (energy xs+bundle s n xs d) ≤ 4*cost s n xs ∧
      4*cost s n xs≤hamming s n := by
  have := spatial (nodup s n) s n
  have := augmented (nodup s n) s n d
  exact ⟨by omega,global_bill s n⟩

theorem confinement (ha : hamming s n<4*(energy (support s n)+B+1)) :
    (∀ d, bundle s n (support s n) d≤B) ∧
      (∀ p∈support s n, radius s n p+1≤2*(part (hue p) (support s n)).length+B) := by
  have hh := local_bill (nodup s n) (s:=s) (n:=n) (fun _ hp => support_mem.mp hp)
  exact near (nodup s n) (fun _ hp => support_mem.mp hp) (Nat.lt_of_le_of_lt hh.2 ha)

theorem equality_test (ha : hamming s n<4*energy (support s n)+4) :
    ∀ C, Regular s n (part C (support s n)) := by
  have := energy_le (nodup s n) s n
  have := global_bill s n
  exact (exact_bill (nodup s n)).mp (by omega)

end
end LangtonsAnt.BlackCountBound.Sluice.RankArea
