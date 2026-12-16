import SignPrefixPhysical

/-!
# Exact prefix length and same-orbit obstruction

H(0)…H(n) denotes n+1 snapshots. The indistinguishable starts
U+18 and U+33 are realized in the very same standard orbit.
No oracle for any future contact deadline is used.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open BlackCountBound.Sluice.HueMarks (cost)
open Decode (Active)

def Eql (H K : Nat → Nat) (n : Nat) : Prop := ∀ j, j≤n → H j=K j

def Enough (s : State) (U n : Nat) : Prop :=
  ∀ t u, Active s t → Active s u → Eql (cost (run s t)) (cost (run s u)) n →
    phase U t=phase U u

variable {i j n t U : Nat} {s : State} {v : Point}

theorem inverse (hi : i<104) : slot (word i 24)=i := checked.1 ⟨i,hi⟩

theorem inject (hi : i<104) (hj : j<104) (he : word i 24=word j 24) : i=j :=
  (inverse hi).symm.trans ((congrArg slot he).trans (inverse hj))

theorem identify (hs : StandardHighwayFrom s U v) (ht : Active s t) :
    slot (key (cost (run s t)) 24)=phase U t := by
  rw [physical hs ht,inverse (by unfold phase;omega : phase U t<104)]

theorem alias (hs : StandardHighwayFrom s U v) :
    Eql (cost (run s (U+18))) (cost (run s (U+33))) 23 ∧
    key (cost (run s (U+18))) 24=0x842580 ∧
    key (cost (run s (U+33))) 24=0x42580 := by
  unfold Eql
  rw [←exact_counts,cycle hs (by decide : 18<104),cycle hs (by decide : 33<104),
    cycle hs (by decide : 18<104),cycle hs (by decide : 33<104)]
  exact checked.2

theorem sharp (hs : StandardHighwayFrom s U v) (n : Nat) : Enough s U n ↔ 24≤n := by
  constructor
  · intro h
    by_cases hh : 24≤n
    · exact hh
    have he := h _ _ (Decode.realizes hs 18 0).1 (Decode.realizes hs 33 0).1
      (fun j hj => (alias hs).1 j (by omega))
    unfold phase at he
    omega
  intro hn a b ha hb he
  have hh := truncated hn (exact_counts.mpr he)
  rw [←identify hs ha,←identify hs hb,hh]

theorem physical_bits (hs : StandardHighwayFrom s U v) (ht : Active s t) (j : Nat) :
    readColor s (t+j)=standardColor (slot (key (cost (run s t)) 24)+j) := by
  rw [identify hs ht]
  obtain ⟨p,w,hp,h⟩ := ht
  exact Decode.raw hs h hp _

end LangtonsAnt.SignTrace.Pulse.Prefix
