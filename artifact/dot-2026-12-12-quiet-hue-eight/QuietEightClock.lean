import QuietHueDecode

/-!
# Repeated channels over at most eight transitions

For each hue C let t be the first possible query at or after a.
When z≤a+8, only t and t+4 can query C in [a,z). If t+4<z
we may need one Boolean to fill the four interior snapshots
t+1,…,t+4; no head positions are decoder arguments.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RangePower.Root.Phase (Hue hue)
open RankUnion (origin Clear)
open HueDecode (Clock Counts first phase wheel channel middle)

abbrev Flags := Hue → Bool

def window (o : Clock) (a z i : Nat) (C : Hue) :=
  let t := first o a C
  decide (t<i ∧ i≤t+4 ∧ t+4<z)

def repeated (o : Clock) (a z : Nat) (C : Hue) :=
  decide (first o a C+4<z)

def request (o : Clock) (A B : Counts) (a z : Nat) (C : Hue) :=
  repeated o a z C && decide (A C=B C ∧ 0<A C)

def need (o : Clock) (A B : Counts) (a z i : Nat) (C : Hue) :=
  window o a z i C && decide (A C=B C ∧ 0<A C)

def read (o : Clock) (A B : Counts) (a z i : Nat) (flags : Flags) (C : Hue) :=
  if i≤first o a C then A C
  else if window o a z i C then middle (A C) (B C) (flags C)
  else B C

def answer (o : Clock) (A B : Counts) (a z i : Nat) (flags : Flags) :=
  HueDecode.sum (read o A B a z i flags)

variable {s : State} {a z i t : Nat} {C : Hue}

theorem index (o : Clock) (C : Hue) : (wheel o (phase o C)).1=C := by
  obtain ⟨⟨x,y⟩,v⟩ := o
  obtain ⟨p,q⟩ := C
  cases x <;> cases y <;> cases v <;> cases p <;> cases q <;> decide

theorem first_color (s : State) (a : Nat) (C : Hue) :
    hue (run s (first (origin s) a C)).pos=C := by
  rw [RankClip.clock,(HueDecode.range _ _ _).2.2]
  have hh := index (origin s) C
  rw [HueDecode.rotation] at hh
  exact hh

theorem first_channel (s : State) (a : Nat) (C : Hue) :
    channel (origin s) (first (origin s) a C)=C := by
  rw [HueDecode.aligned]
  exact first_color _ _ _

theorem queries (ha : a≤t) (ht : t<z) (hg : z≤a+8) (hc : hue (run s t).pos=C) :
    t=first (origin s) a C ∨ t=first (origin s) a C+4 := by
  have := HueDecode.visits hc
  have := HueDecode.range (origin s) a C
  omega

theorem clear_after (hg : z≤a+8) (hi : first (origin s) a C<i)
    (hw : window (origin s) a z i C≠true) : Clear s C i z := by
  intro t ht hz hc
  have := HueDecode.range (origin s) a C
  have := queries (a:=a) (by omega) hz hg hc
  apply hw
  unfold window
  exact decide_eq_true (by omega)

theorem clear_tail (hg : z≤a+8) : Clear s C (first (origin s) a C+5) z := by
  intro t ht hz hc
  have := HueDecode.range (origin s) a C
  have := queries (a:=a) (by omega) hz hg hc
  omega

theorem repeat_count (o : Clock) (a z : Nat) (C : Hue) :
    repeated o a z C=true ↔ first o a C-a<z-a-4 := by
  have := HueDecode.range o a C
  rw [repeated,decide_eq_true_eq]
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueEight
