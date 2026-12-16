import QuietPascalGroup

/-!
# A phase-independent alphabet and its relaxed optimum

Take the product of four central coefficients according to the
clock slot lengths. This is an upper bound for all ant orbits.
It is a sharp uniform bound if the only restrictions are the
clock and nonnegative unit counter moves.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal
open RankUnion (origin)
open HueDecode (Clock Counts counts)
open HueBallot (budget product)
open XorArea (support)

def decrease (x y m : Nat) := (x+m-y)/2

def raw (o : Clock) (A B : Counts) (a n : Nat) : Counts :=
  fun C => let m := HueBallot.slots o a n C
           choose m (decrease (A C) (B C) m)

def terminal (o : Clock) (a n : Nat) : Counts :=
  fun C => let m := HueBallot.slots o a n C
           m+m-2*(m/2)

theorem observed (o : Clock) (A B : Counts) (a n : Nat) :
    budget o A B a n=product (fun C => formula (A C) (B C) (HueBallot.slots o a n C)) :=
  congrArg product (funext (fun C => exact_ways (A C) (B C) (HueBallot.slots o a n C)))

theorem bounded (o : Clock) (A B : Counts) (a n : Nat) :
    budget o A B a n≤product (raw o A B a n) :=
  monotone (fun _ => binomial _ _ _)

theorem ceiling (o : Clock) (A B : Counts) (a n : Nat) :
    product (raw o A B a n)≤cap n := by
  rw [cap,←braid o a]
  exact monotone (fun _ => maximum _ _)

theorem estimate (o : Clock) (A B : Counts) (a n : Nat) :
    budget o A B a n≤cap n :=
  Nat.le_trans (bounded _ _ _ _ _) (ceiling _ _ _ _ _)

theorem attained (o : Clock) (a n : Nat) :
    budget o (HueBallot.slots o a n) (terminal o a n) a n=cap n := by
  rw [cap,←braid o a]
  exact congrArg product (funext (fun C => maximal (HueBallot.slots o a n C)))

theorem optimal (o : Clock) (a n K : Nat) :
    (∀ A B, HueBallot.Covers o A B a n K) ↔ cap n≤K := by
  constructor
  · intro h
    have hh := HueBallot.requires (h (HueBallot.slots o a n) (terminal o a n))
    rwa [attained] at hh
  intro h A B
  exact HueBallot.enough (Nat.le_trans (estimate _ _ _ _ _) h)

theorem code (s : State) (a n : Nat) :
    ∃ v<cap n, ∀ i, a≤i → i≤a+n →
      HueBallot.answer (origin s) (counts s a) (counts s (a+n)) a n v i=
        (support s i).length := by
  obtain ⟨v,hv,he⟩ := HueBallot.exact_code s a n
  exact ⟨v,Nat.lt_of_lt_of_le hv (estimate _ _ _ _ _),he⟩

theorem capacity (a n : Nat) : HueEight.Capacity a (a+n) (cap n) :=
  HueBallot.capacity (fun o A B => estimate o A B a n)

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
