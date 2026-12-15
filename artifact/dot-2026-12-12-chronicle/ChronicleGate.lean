import ChronicleFinite
import GuideSearch

/-!
# The least uniform discovery horizon by bounded finite search

The Boolean predicate allReady k n tests all legal n-bit histories
using finite prefix models. Its meaning is exact for arbitrary boards.
A bound on the number of prefixes to test is supplied separately.
-/
namespace LangtonsAnt.Pigment.Chronicle
open Strata Ledger
set_option maxHeartbeats 0
variable {x : Stream} {n k m u : Nat}

def allReady (k n : Nat) : Bool :=
  (Gloss.dictionary n n).all (fun xs => decide (k≤total (model xs).toState n))

def Recovers (k n : Nat) :=
  ∀ x, Physical x → ∀ y, Physical y → Near x y n → Near (unpack x) (unpack y) k

theorem price_le (a : Physical x) (n : Nat) : price x n≤n := by
  rw [price_formula a]
  have b : (word (unpack x) (size x n)).length=size x n := by simp [word]
  unfold charge
  exact Nat.le_trans List.count_le_length (Nat.le_trans (Nat.le_of_eq b) (pace _ _))

theorem listed (a : Physical x) (n : Nat) : word x n∈Gloss.dictionary n n :=
  Gloss.at_most.mpr ⟨board x n,price_le a n,word_eq.mpr (physical_iff.mp a n)⟩

theorem ready_iff : allReady k n=true ↔ ∀ x, Physical x → k≤size x n := by
  unfold allReady
  rw [List.all_eq_true]
  constructor
  · exact fun h x a => of_decide_eq_true (h _ (listed a n))
  intro h xs u
  obtain ⟨f,_,rfl⟩ := Gloss.at_most.mp u
  exact decide_eq_true (h _ ⟨f.toState,rfl⟩)

theorem universal : allReady k n=true ↔ Recovers k n := by
  rw [ready_iff]
  exact ⟨fun a _ b => (recover_iff b).mpr (a _ b),
    fun h _ b => (recover_iff b).mp (h _ b)⟩

theorem growth (a : Recovers k n) (l : n≤m) : Recovers k m :=
  fun _ b _ c h => a _ b _ c (h.short l)

def earliest (u k : Nat) := (Guide.first (allReady k) (u+1)).getD u

theorem earliest_le (a : Recovers k u) : earliest u k≤u := by
  obtain ⟨i,l,e⟩ := Guide.hit (Nat.lt_succ_self _) (universal.mpr a)
  rw [earliest,e]
  exact l

theorem earliest_iff (a : Recovers k u) :
    Recovers k n ↔ earliest u k≤n := by
  obtain ⟨i,l,e⟩ := Guide.hit (Nat.lt_succ_self _) (universal.mpr a)
  rw [earliest,e]
  change _ ↔ i≤n
  constructor
  · intro h
    by_cases b : n≤u
    · obtain ⟨j,r,w⟩ := Guide.hit (Nat.lt_succ_of_le b) (universal.mpr h)
      rw [e,Option.some.injEq] at w
      omega
    omega
  exact growth (universal.mp (Guide.sound e).2)

def Horizon (D : Nat → Nat) := ∀ k, Recovers k (D k)

def decoder (D : Nat → Nat) (x : Stream) : Stream :=
  fun i => (scan x i (D (i+1))).getD false

theorem decoded {D : Nat → Nat} (h : Horizon D) (a : Physical x) :
    decoder D x=unpack x := by
  funext i
  have l : i<size x (D (i+1)) := (recover_iff a).mp (h (i+1) x a)
  rw [decoder,scan_yes a l]
  rfl

theorem decoder_homeo {D : Nat → Nat} (h : Horizon D) :
    Homeomorphism Physical expand (decoder D) := by
  refine ⟨physical,?_,?_,homeomorphism.direct,?_⟩
  · intro z
    rw [decoded h (physical _),split]
  · intro x a
    rw [decoded h a,reassemble a]
  intro x a n
  refine ⟨D n,?_⟩
  intro y b u
  rw [decoded h a,decoded h b]
  exact h n x a y b u

#print axioms listed
#print axioms ready_iff
#print axioms universal
#print axioms earliest_le
#print axioms earliest_iff
#print axioms decoded
#print axioms decoder_homeo
end LangtonsAnt.Pigment.Chronicle
