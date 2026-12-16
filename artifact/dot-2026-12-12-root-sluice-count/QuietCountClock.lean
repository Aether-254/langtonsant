import QuietRankFive

/-!
# A count-only interface with no endpoint positions

The four-phase clock is determined by the initial hue and heading
axis. All decoder functions in this file take only scalar times,
this clock, two counts for each hue, and a single Boolean.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueDecode
open RangePower.Root.Phase (Hue hue)
open RankUnion (origin)

abbrev Clock := Hue × Bool
abbrev Counts := Hue → Nat

def turn (o : Clock) : Clock :=
  if o.2 then ((!o.1.1,o.1.2),false) else ((o.1.1,!o.1.2),true)

def wheel (o : Clock) : Nat → Clock
  | 0 => o
  | k+1 => turn (wheel o k)

def channel (o : Clock) (a : Nat) := (wheel o (a%4)).1

def phase (o : Clock) (C : Hue) : Nat :=
  if o.1=C then 0
  else if (turn o).1=C then 1
  else if (turn (turn o)).1=C then 2
  else 3

def first (o : Clock) (a : Nat) (C : Hue) := a+((phase o C+4-a%4)%4)

def middle (A B : Nat) (hit : Bool) :=
  if A=B then
    if A=0 then 1 else if hit then A-1 else A+1
  else (A+B)/2

def need (o : Clock) (A B : Counts) (a z i : Nat) : Bool :=
  let C := channel o a
  decide (a<i ∧ i<z ∧ z=a+5 ∧ A C=B C ∧ 0<A C)

def read (o : Clock) (A B : Counts) (a z i : Nat) (hit : Bool) (C : Hue) :=
  if i≤a then A C
  else if z≤i then B C
  else if z=a+5 ∧ C=channel o a then middle (A C) (B C) hit
  else if i≤first o a C then A C else B C

def sum (v : Counts) := v (false,false)+v (false,true)+v (true,false)+v (true,true)

def answer (o : Clock) (A B : Counts) (a z i : Nat) (hit : Bool) :=
  sum (read o A B a z i hit)

theorem rotation (s : State) (k : Nat) : wheel (origin s) k=origin (run s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wheel,ih,run_succ,RankUnion.next];rfl

theorem aligned (s : State) (a : Nat) :
    channel (origin s) a=RankFive.tone s a := by
  rw [channel,rotation,RankFive.tone,RankClip.clock s a]
  rfl

theorem slot (s : State) (C : Hue) : phase (origin s) C=RankClip.phase s C := by
  have h₁ : turn (origin s)=origin (run s 1) := rotation s 1
  have h₂ : turn (turn (origin s))=origin (run s 2) := rotation s 2
  rw [phase,h₂,h₁]
  rfl

theorem visits {s : State} {t : Nat} {C : Hue} (h : hue (run s t).pos=C) :
    t%4=phase (origin s) C := by
  rw [slot]
  exact RankClip.query h

theorem range (o : Clock) (a : Nat) (C : Hue) :
    a≤first o a C ∧ first o a C≤a+3 ∧ first o a C%4=phase o C := by
  have ht : phase o C≤3 := by
    unfold phase
    split
    · decide
    split
    · decide
    split <;> decide
  unfold first
  omega

end LangtonsAnt.BlackCountBound.Sluice.HueDecode
