import QuietBallotMinimum

/-!
# One shared Hamming message, with no restriction on gap length

The ordinal bound is a function of the clock, bracket and eight
counts themselves. This is an upper bound for the physical problem;
the matching relaxed lower bound concerns a larger model.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open RankUnion (origin)
open HueDecode (Clock Counts counts)
open XorArea (support)

noncomputable section

def size (s : State) (a n : Nat) :=
  budget (origin s) (counts s a) (counts s (a+n)) a n

def message (s : State) (a n : Nat) :=
  encode (origin s) (counts s (a+n)) (counts s) a n

theorem range (s : State) (a n : Nat) : message s a n<size s a n :=
  fits (physical s a n) rfl

theorem positive (s : State) (a n : Nat) : 0<size s a n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (range s a n)

theorem decoding (s : State) {a n i : Nat} (ha : a≤i) (hz : i≤a+n) :
    read (origin s) (counts s a) (counts s (a+n)) a n (message s a n) i=counts s i :=
  recovers (physical s a n) rfl i ha hz

theorem correct (s : State) {a n i : Nat} (ha : a≤i) (hz : i≤a+n) :
    answer (origin s) (counts s a) (counts s (a+n)) a n (message s a n) i=
      (support s i).length := by
  rw [answer,decoding s ha hz,total]

theorem exact_code (s : State) (a n : Nat) :
    ∃ v<size s a n, ∀ i, a≤i → i≤a+n →
      answer (origin s) (counts s a) (counts s (a+n)) a n v i=(support s i).length :=
  ⟨message s a n,range _ _ _,fun _ ha hz => correct s ha hz⟩

theorem no_message {s : State} {a n i : Nat} (hs : size s a n=1) (ha : a≤i) (hz : i≤a+n) :
    answer (origin s) (counts s a) (counts s (a+n)) a n 0 i=(support s i).length := by
  have := range s a n
  have he : 0=message s a n := by omega
  exact he.symm ▸ correct s ha hz

theorem capacity {a n K : Nat} (h : ∀ o A B, budget o A B a n≤K) :
    HueEight.Capacity a (a+n) K := by
  refine ⟨fun o A B => answer o A B a n,?_⟩
  intro f
  obtain ⟨v,hv,he⟩ := exact_code f.toState a n
  exact ⟨v,Nat.lt_of_lt_of_le hv (h _ _ _),he⟩

end
end LangtonsAnt.BlackCountBound.Sluice.HueBallot
