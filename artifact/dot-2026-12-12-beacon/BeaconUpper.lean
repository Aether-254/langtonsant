import BeaconScan

/-!
# At most C changes, no supplied C or pose

On arbitrary finite boards this read-only estimator incurs at most
one revision per prediction error. Eventual correctness of the phase
label itself requires the standard-tail promise.
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {f : FiniteState} {n i : Nat}

theorem debt (f : FiniteState) (n : Nat) :
    changes (viewPhase f) n≤errors f n ∧
      (changes (viewPhase f) n=errors f n → Phase (draft f n).toState (viewPhase f n)) := by
  induction n with
  | zero =>
    have blankFirst : (draft f 0).toState=blank := by
      simp [draft,tape,model,collect,FiniteState.toState,blank]
    refine ⟨Nat.le_refl _,fun _ => ?_⟩
    rw [blankFirst,view_eq,hold]
    exact ⟨12080,⟨_,blank_standard⟩,rfl⟩
  | succ n ih =>
    have inc : errors f n≤errors f (n+1) := Scribe.mono _ _ (Nat.le_succ _)
    simp only [changes,next]
    cases q : probe (draft f (n+1)) (n+1) with
    | none =>
      simp only [Option.getD_none,ite_true,Nat.add_zero]
      refine ⟨Nat.le_trans ih.1 inc,?_⟩
      intro a
      rw [stable_cost (Nat.le_succ n) (by omega : errors f (n+1)≤errors f n)]
      exact ih.2 (by omega)
    | some a =>
      have h := observed q
      simp only [Option.getD_some]
      refine ⟨?_,fun _ => h⟩
      by_cases b : changes (viewPhase f) n<errors f (n+1)
      · split <;> omega
      rw [stable_cost (Nat.le_succ n) (by omega : errors f (n+1)≤errors f n)] at h
      have eq := unique (ih.2 (by omega)) h
      simp [eq]
      omega

theorem capped (f : FiniteState) (n : Nat) :
    changes (viewPhase f) n≤f.black.length :=
  Nat.le_trans (debt _ _).1 (Guide.capped _ _)

theorem settles (h : Phase f.toState i) : Settles (viewPhase f) i := by
  obtain ⟨n,a,g⟩ := identified f
  obtain ⟨t,b⟩ := (eventuallyStandard_iff_checkEntry (draft f n)).mp (by
    obtain ⟨u,v,_⟩ := shift a.symm h
    obtain ⟨_,p⟩ := v
    exact ⟨u,_,diagonal_rotated_southwest _,standard_of_trace p.2⟩)
  refine ⟨n+t+1,?_⟩
  rintro (_|k) l
  · omega
  obtain ⟨j,o⟩ := visible b (g (k+1) (by omega)) (show t≤k+1 from by omega)
  rw [next,o,Option.getD_some]
  have q := observed o
  rw [g _ (by omega)] at q
  exact unique (shift a q) h

def answer (xs : List Bool) : Bool := tag (readout xs)

theorem answer_cap (f : FiniteState) (n : Nat) :
    changes (fun k => answer (tape f.toState k)) n≤f.black.length :=
  Nat.le_trans (postprocess (viewPhase f) tag n) (capped _ _)

theorem solve (h : EventuallyStandard f.toState) :
    ∃ b, Bit f.toState b ∧ Settles (fun n => answer (tape f.toState n)) b := by
  obtain ⟨i,p⟩ := exists_phase h
  obtain ⟨n,a⟩ := settles p
  exact ⟨tag i,⟨i,p,rfl⟩,n,fun k l => congrArg tag (a k l)⟩

#print axioms debt
#print axioms capped
#print axioms settles
#print axioms answer_cap
#print axioms solve
end LangtonsAnt.Pigment.Beacon
