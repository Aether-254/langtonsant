import QuietBallotDistinct

/-!
# Minimum alphabet for the relaxed clock model

A single scalar-trace decoder must work for every legal counter
schedule with fixed observations. For this relaxed problem the
product budget is exactly necessary and sufficient. Only the
sufficiency direction is asserted for ant trajectories.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open HueDecode (Clock Counts sum)

def Covers (o : Clock) (A B : Counts) (a n K : Nat) :=
  ∃ d : Nat → Nat → Nat, ∀ V, Path o A B a n V →
    ∃ v<K, ∀ i, a≤i → i≤a+n → d v i=sum (V i)

variable {o : Clock} {A B : Counts} {a n K : Nat}

theorem enough (h : budget o A B a n≤K) : Covers o A B a n K := by
  refine ⟨answer o A B a n,?_⟩
  rintro V ⟨rfl,hb,hv⟩
  exact ⟨encode o B V a n,Nat.lt_of_lt_of_le (fits hv hb) h,fun i ha hz =>
    congrArg sum (recovers hv hb i ha hz)⟩

theorem requires (h : Covers o A B a n K) : budget o A B a n≤K := by
  classical
  obtain ⟨d,hd⟩ := h
  let P (m v : Nat) := v<budget o A B a n ∧
    ∀ i, a≤i → i≤a+n → d m i=sum (read o A B a n v i)
  let index (m : Nat) := if he : ∃ v, P m v then Classical.choose he else 0
  have hs : List.range (budget o A B a n)⊆(List.range K).map index := by
    intro v hv
    have hx := List.mem_range.mp hv
    obtain ⟨m,hm,hh⟩ := hd _ (materialize hx)
    have ha : ∃ w, P m w := ⟨v,hx,hh⟩
    refine List.mem_map.mpr ⟨m,List.mem_range.mpr hm,?_⟩
    dsimp only [index]
    rw [dite_eq_left ha]
    have he := Classical.choose_spec ha
    exact distinct he.1 hx (fun i hi hz => (he.2 i hi hz).symm.trans (hh i hi hz))
  simpa using List.nodup_range.length_le_of_subset hs

theorem relaxed_minimum : Covers o A B a n K ↔ budget o A B a n≤K :=
  ⟨requires,enough⟩

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
