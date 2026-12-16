import QuietEightCode

/-!
# A counting test for messages shared across snapshots

Use four probe times 7,…,10. For any fixed later endpoint z≥10,
a single message and a single fixed observation determine all four
answers simultaneously. A list of distinct realizable probe traces
thus gives a lower bound on the alphabet size.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RankUnion (origin)
open HueDecode (Clock Counts counts hit)
open XorArea (support)

def vector (v : Counts) := [v (true,true),v (false,true),v (false,false),v (true,false)]

def values (p q r u : Nat) : Counts
  | (true,true) => p
  | (false,true) => q
  | (false,false) => r
  | (true,false) => u

def clock0 : Clock := ((true,true),true)
def base := values 2 2 1 1

def trace (s : State) :=
  [(support s 7).length,(support s 8).length,(support s 9).length,(support s 10).length]

def history (s : State) := [hit s 6,hit s 7,hit s 8,hit s 9]

def Gives (z : Nat) (B : Counts) (T : List Nat) :=
  ∃ f : FiniteState, origin f.toState=clock0 ∧ counts f.toState 6=base ∧
    counts f.toState z=B ∧ trace f.toState=T

theorem vector_inj {v w : Counts} (h : vector v=vector w) : v=w := by
  simp only [vector,List.cons.injEq,and_true] at h
  funext C
  obtain ⟨x,y⟩ := C
  cases x <;> cases y <;> exact (by first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2)

theorem lower {z K : Nat} {B : Counts} {T : List (List Nat)} (hz : 10≤z)
    (hc : Capacity 6 z K) (hd : T.Nodup) (hw : ∀ t∈T, Gives z B t) : T.length≤K := by
  obtain ⟨d,h⟩ := hc
  let outputs := (List.range K).map (fun v =>
    [d clock0 base B v 7,d clock0 base B v 8,d clock0 base B v 9,d clock0 base B v 10])
  have hl : outputs.length=K := by simp [outputs]
  rw [←hl]
  apply hd.length_le_of_subset
  intro t ht
  obtain ⟨f,ho,ha,hb,he⟩ := hw t ht
  obtain ⟨v,hv,hh⟩ := h f
  refine List.mem_map.mpr ⟨v,List.mem_range.mpr hv,?_⟩
  rw [ho,ha,hb] at hh
  rw [hh 7 (by decide) (by omega),hh 8 (by decide) (by omega),
    hh 9 (by decide) (by omega),hh 10 (by decide) hz,←he]
  rfl

end LangtonsAnt.BlackCountBound.Sluice.HueEight
