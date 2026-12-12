import BulkCorrect

/-! Early rejection of contradictory diagonal constraints. Rejection
is allowed only when the partial packed system has no real clock model.
The checked paths receive exactly the usual closure. -/
namespace LangtonsAnt.RankPorts.Packed.Bulk

def guardedSteps (n h c : Nat) : Nat → Nat → Option Nat
  | 0, u => some u
  | j+1, u =>
    if digit (extract n j u) j ≤ 16384 then
      guardedSteps n h c j (relax n h c j u)
    else none

def guardedClose (m : Table) : Option Table :=
  let n := m.length
  (guardedSteps n (ones n) (spread n n) n (pack n m)).bind fun u =>
    let out := unpack n u
    if consistent out then some out else none

theorem Model.raw_diag {ts : List Int} {m : Table} (h : Model ts m)
    {j : Nat} (hj : j<ts.length) :
    digit (extract ts.length j (pack ts.length m)) j≤16384 := by
  have he := (good h).extract_eq (show j<m.length by rw [h.size];omega)
  rw [he]
  have hh := ((h.row j hj).at_digit hj).1
  omega

theorem guardedSteps_eq_on_model {ts : List Int} {m : Table} (h : Model ts m) {k : Nat}
    (hk : k≤ts.length) :
    guardedSteps ts.length (ones ts.length) (spread ts.length ts.length) k
      (pack ts.length m) =
    some (steps ts.length (ones ts.length) (spread ts.length ts.length) k (pack ts.length m)) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have hlt : k<ts.length := by omega
    rw [guardedSteps, steps, ite_eq_left (Model.raw_diag h hlt), relax_eq h hlt]
    exact ih (h.sweep_ok hlt) (by omega)

theorem guardedClose_eq_on_model {ts : List Int} {m : Table} (h : Model ts m) :
    guardedClose m = some (Bulk.close m) := by
  unfold guardedClose Bulk.close
  simp only [h.size,guardedSteps_eq_on_model h (Nat.le_refl _),Option.bind_some]
  have hc := (close_ok h).consistent_eq
  unfold Bulk.close at hc
  rw [h.size] at hc
  rw [hc]
  rfl

theorem guardedClose_sound {ts : List Int} {m : Table} (h : Model ts m) :
    ∃ q, guardedClose m=some q ∧ Model ts q :=
  ⟨Bulk.close m, guardedClose_eq_on_model h,close_ok h⟩

#print axioms guardedClose_eq_on_model
#print axioms guardedClose_sound

end LangtonsAnt.RankPorts.Packed.Bulk
