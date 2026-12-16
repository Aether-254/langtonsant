import QuietBallotCost

/-!
# Every ant trajectory supplies a legal sign schedule

Only the current hue may change on any one transition. Its
count changes by one, and a downward move must start positive.
The converse is not assumed: these rules ignore geometry.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open RangePower.Root.Phase (Hue hue part_lengths)
open RankUnion (origin mass)
open HueDecode (Clock Counts channel counts)
open XorArea (support)

abbrev Schedule := Nat → Counts

def Move (C : Hue) (A D : Counts) :=
  D=up A C ∨ (0<A C ∧ D=down A C)

def Legal (o : Clock) (V : Schedule) (a n : Nat) :=
  ∀ j, a≤j → j<a+n → Move (channel o j) (V j) (V (j+1))

theorem along {s : State} {a : Nat} (C : Hue)
    (hn : channel (origin s) a≠C) : counts s (a+1) C=counts s a C := by
  apply Eq.symm
  apply RankUnion.steady (by omega)
  intro t ha hz
  rw [show t=a by omega]
  rw [HueDecode.aligned] at hn
  exact hn

theorem update {s : State} {a x : Nat}
    (hh : counts s (a+1) (channel (origin s) a)=x) :
    counts s (a+1)=put (counts s a) (channel (origin s) a) x := by
  funext C
  by_cases he : channel (origin s) a=C
  · subst C
    simpa [put] using hh
  simpa [put,he] using along C he

theorem physical (s : State) (a n : Nat) : Legal (origin s) (counts s) a n := by
  intro j _ _
  let C := channel (origin s) j
  have hh : hue (run s j).pos=C := (HueDecode.aligned s j).symm
  have ht := RankFive.edge hh
  split at ht
  · right
    constructor
    · change 0<mass s C j
      omega
    apply update
    change mass s C (j+1)=mass s C j-1
    omega
  left
  exact update ht

theorem total (s : State) (i : Nat) : HueDecode.sum (counts s i)=(support s i).length :=
  part_lengths _

theorem Legal.tail {o : Clock} {V : Schedule} {a n : Nat} (h : Legal o V a (n+1)) :
    Legal o V (a+1) n :=
  fun j hj ht => h j (by omega) (by omega)

theorem Legal.head {o : Clock} {V : Schedule} {a n : Nat} (h : Legal o V a (n+1)) :
    Move (channel o a) (V a) (V (a+1)) :=
  h a (by omega) (by omega)

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
