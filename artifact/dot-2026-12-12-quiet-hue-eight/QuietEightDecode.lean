import QuietEightClock

/-!
# Exact decoding using the first-query flags

A flag asks whether that hue's first queried site in the bracket
is already changed just before its query. Equivalently it asks
membership in the earlier endpoint's difference set, since no
previous transition of that hue has occurred in the bracket.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue hue part_lengths)
open RankUnion (origin mass)
open HueDecode (counts first hit middle)
open XorArea (support)
noncomputable section

def flags (s : State) (a : Nat) : Flags :=
  fun C => hit s (first (origin s) a C)

variable {s : State} {a z i : Nat} {C : Hue}

theorem start_bit (s : State) (a : Nat) (C : Hue) :
    flags s a C=decide ((run s (first (origin s) a C)).pos∈support s a) := by
  have ht := HueDecode.range (origin s) a C
  have hq := HueDecode.unqueried (Nat.le_refl (first (origin s) a C))
  have hh := RankUnion.static ht.1 hq (first_color s a C)
  rw [flags,hit,decide_eq_decide,XorArea.support_mem,XorArea.support_mem,hh]

theorem mixed (hg : z≤a+8) (hw : window (origin s) a z i C=true) :
    middle (mass s C a) (mass s C z) (flags s a C)=mass s C i := by
  let t := first (origin s) a C
  have ht := HueDecode.range (origin s) a C
  have he : t<i ∧ i≤t+4 ∧ t+4<z := of_decide_eq_true hw
  have hl := RankUnion.steady ht.1 (HueDecode.unqueried (Nat.le_refl _))
  have hr := RankUnion.steady (show t+5≤z by omega) (clear_tail (C:=C) hg)
  have hm := HueDecode.repeated s he.1 (by omega)
  unfold t at *
  rw [first_channel] at hm
  rw [hl,←hr]
  exact hm

theorem correct_hue (s : State) (C : Hue) (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    read (origin s) (counts s a) (counts s z) a z i (flags s a) C=mass s C i := by
  unfold read counts
  split
  · rename_i he
    exact RankUnion.steady ha (HueDecode.unqueried he)
  rename_i he
  split
  · rename_i hw
    exact mixed hg hw
  rename_i hw
  exact (RankUnion.steady hz (clear_after hg (by omega) hw)).symm

theorem decoding (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    read (origin s) (counts s a) (counts s z) a z i (flags s a)=counts s i :=
  funext (fun C => correct_hue s C ha hz hg)

theorem correct (s : State) (ha : a≤i) (hz : i≤z) (hg : z≤a+8) :
    answer (origin s) (counts s a) (counts s z) a z i (flags s a)=(support s i).length := by
  rw [answer,decoding s ha hz hg]
  exact part_lengths (support s i)

end
end LangtonsAnt.BlackCountBound.Sluice.HueEight
