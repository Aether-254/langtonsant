import SignTracePulse

/-!
# Prefix disagreement bits via the four-step query clock

Index j is the absolute target query of the guide. Only j−4, j−8,
... can re-query the same site; hence a prefix of length 24 needs
at most five comparisons for each target.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open Delta (atSite Same)
open LangtonsAnt.Onset (guide rowX rowY)

def same (j k : Nat) : Bool :=
  (rowX (j%104)+2*(k/104) == rowX (k%104)+2*(j/104)) &&
  (rowY (j%104)+2*(k/104) == rowY (k%104)+2*(j/104))

def past (j : Nat) : Nat → Bool
  | 0 => false
  | n+1 => same j (j-4*(n+1)) ^^ past j n

def digit (i k : Nat) := past (i+k) (k/4)

theorem same_site (j k : Nat) : same j k=true ↔ Same guide k j := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,Same,site,pos,point,Prod.mk.injEq]
  omega

theorem change (j k : Nat) : same j k=(atSite guide (k+1) j ^^ atSite guide k j) := by
  rw [Bool.eq_iff_iff,same_site,←Delta.difference_iff]
  cases atSite guide (k+1) j <;> cases atSite guide k j <;> decide

theorem gap (s : State) {a b j : Nat} (hl : a≤b) (hu : b≤a+3) (hr : b%4=j%4) :
    atSite s b j=atSite s a j := by
  have hh (i : Nat) (ha : a≤i) (hb : i<b) : atSite s (i+1) j=atSite s i j := by
    apply Classical.byContradiction
    intro he
    have hm := Wall.clock (Delta.difference_iff.mp he)
    omega
  clear hu hr
  induction hl with
  | refl => rfl
  | @step k hk ih =>
    have hp := hh k hk (by omega)
    rw [Nat.succ_eq_add_one,hp]
    exact ih fun i hi hu => hh _ hi (by omega)

theorem ledger (j n : Nat) (hn : 4*n≤j) :
    past j n=(readColor guide j ^^ atSite guide (j-4*n) j) := by
  induction n with
  | zero =>
    rw [past,show j-4*0=j by omega]
    change false=(readColor guide j ^^ readColor guide j)
    simp
  | succ n ih =>
    have hh := gap guide (a:=j-4*(n+1)+1) (b:=j-4*n) (j:=j)
      (by omega) (by omega) (by omega)
    rw [past,change,ih (by omega),hh]
    cases readColor guide j <;> cases atSite guide (j-4*(n+1)+1) j <;>
      cases atSite guide (j-4*(n+1)) j <;> decide

theorem measures (i k : Nat) :
    digit i k=signal (run guide i).board (run guide i) k := by
  have hh := gap guide (a:=i) (b:=i+k-4*(k/4)) (j:=i+k)
    (by omega) (by omega) (by omega)
  rw [digit,ledger _ _ (by omega),hh,signal,readColor,readColor,atSite,run_add]

end LangtonsAnt.SignTrace.Pulse.Prefix
