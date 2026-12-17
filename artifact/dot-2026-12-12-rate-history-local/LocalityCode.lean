import LocalitySharp
import FocusDecode

/-!
# A 101-bit test and an exact checker for larger intervals
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

open Wheel Wheel.Focus

/-- Decode the first 100 symbols, then also enforce the crossing
symbol. The second comparison rejects any wrong-length input. -/
def check (xs : List Bool) : Bool :=
  match decode 0 (xs.take 100) with
  | none => false
  | some u => decide ((List.range 101).map u=xs)

def wordAt (w : Nat → Bool) (b : Nat) := (List.range 101).map (slide w b)

/-- k+1 successive local panels cover k+101 consecutive symbols. -/
def runCheck (w : Nat → Bool) (b k : Nat) :=
  (List.range (k+1)).all (fun i => check (wordAt w (b+i)))

variable {xs : List Bool} {w : Nat → Bool} {b k : Nat}

private theorem front (u : Nat → Bool) :
    ((List.range 101).map u).take 100=panel u 0 := by
  have h : slide u 0=u := funext (fun i => by simp [slide])
  rw [←List.map_take,List.take_range,panel,h]
  rfl

theorem check_iff : check xs=true ↔ ∃ u∈atlas, (List.range 101).map u=xs := by
  constructor
  · intro h
    unfold check at h
    cases e : decode 0 (xs.take 100) with
    | none => rw [e] at h;contradiction
    | some u =>
      rw [e] at h
      exact ⟨u,(decode_some.mp e).1,of_decide_eq_true h⟩
  rintro ⟨u,hu,rfl⟩
  have he : decode 0 (panel u 0)=some u := decode_some.mpr ⟨hu,rfl⟩
  rw [check,front,he]
  exact decide_eq_true rfl

theorem check_length (h : check xs=true) : xs.length=101 := by
  obtain ⟨u,_,rfl⟩ := check_iff.mp h
  rw [List.length_map,List.length_range]

theorem check_word : check (wordAt w b)=true ↔ Allowed w b 101 := by
  rw [check_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,fun i hi => List.map_inj_left.mp he.symm i (List.mem_range.mpr hi)⟩
  rintro ⟨u,hu,he⟩
  exact ⟨u,hu,List.map_congr_left (fun i hi => (he i (List.mem_range.mp hi)).symm)⟩

theorem run_iff : runCheck w b k=true ↔ Allowed w b (k+101) := by
  rw [runCheck,List.all_eq_true,interval (by omega)]
  constructor
  · intro h c hc he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hc
    exact check_word.mp (h i (List.mem_range.mpr (by omega)))
  intro h i hi
  have he := List.mem_range.mp hi
  exact check_word.mpr (h _ (by omega) (by omega))

theorem all_checks : (∀ b, check (wordAt w b)=true) ↔ w∈atlas := by
  rw [←local_iff (n:=101) (by decide)]
  exact forall_congr' (fun _ => check_word)

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.check_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.check_length
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.check_word
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.run_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality.all_checks
