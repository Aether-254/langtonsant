import VaultCrest
import VaultPairs

/-! Whole-support charges imply a compact lower prefix at exact period 138.
There is no computational hypothesis in this module. -/
namespace LangtonsAnt.RankPorts.Vault.Short138

def upperFloor (n : Nat) : Nat := 36 + 2*(n-7) + n%2 - 1

def limit (d : Nat) : Nat := 69 - upperFloor (16-d)

theorem upper_mass (w : Word) {n : Nat} (hn : 7≤n) (hw : n≤w.span) :
    upperFloor n≤w.mass true n := by
  have h7 : 7≤layerWidth w.P w.read := by
    have hc := w.span_cast
    unfold layerWidth
    omega
  have hm := top_seven w.ok w.drift h7
  rw [← w.mass_charge] at hm
  have hg := w.mass_gap_sharp true (d:=7) hn hw
  unfold upperFloor
  omega

theorem lower_limit (w : Word) (hp : w.P=138) (hw : w.span=16)
    {d : Nat} (hd : d≤9) : w.mass false d≤limit d := by
  have hm := w.split_mass false (d:=d) (n:=16-d) (by omega)
  simp only [Bool.not_false,hp] at hm
  have hU := upper_mass w (n:=16-d) (by omega) (by omega)
  unfold limit
  omega

theorem lower_trimmed (w : Word) (hp : w.P=138) (hw : w.span=16)
    (hs : w.side=false) (hd : w.depth=9) : w.Trimmed := by
  have hm := lower_limit w hp hw (d:=9) (by decide)
  change w.mass false 9≤33 at hm
  have h8 : 8≤layerWidth w.P w.read := by
    have ht := w.span_cast
    unfold layerWidth
    omega
  have hb := bottom_eight w.ok w.drift h8
  rw [← w.mass_charge] at hb
  have hstep := w.mass_step false 8
  change w.mass false 9 = w.mass false 8 + w.cross false 8 at hstep
  apply w.trimmed_of_budget (by omega) (by omega)
  · simpa only [hd,hs] using (show w.mass false 9≤38 by omega)
  · rw [hd,hs,show 9-1=8 by decide]
    omega

#print axioms upper_mass
#print axioms lower_limit
#print axioms lower_trimmed
end LangtonsAnt.RankPorts.Vault.Short138
