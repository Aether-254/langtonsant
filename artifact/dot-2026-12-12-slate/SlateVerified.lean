import SlateBatch

/-!
# The highway conjecture as one arithmetical family of executable levels

Every nonblank finite-board stream occurs at a unique finite row in
the exhaustive, disjoint list of levels. Existence of fuel for each
level is equivalent to the conjecture, not proved unconditionally.
-/
namespace LangtonsAnt.Pigment.Slate
open Strata Ledger
set_option maxHeartbeats 0
variable {n d k m : Nat}

def level (n fuel : Nat) : Bool :=
  (List.range (n+1)).all (fun d => batch n d fuel)

theorem batch_later (l : k≤m) (h : batch n d k=true) : batch n d m=true :=
  List.all_eq_true.mpr (fun _ e => later l (List.all_eq_true.mp h _ e))

theorem level_iff :
    (∃ fuel, level n fuel=true) ↔ ∀ d x, Last x n d → Standard x := by
  unfold level
  rw [uniform (fun fuel d => batch n d fuel) (fun _ _ _ l => batch_later l)]
  constructor
  · intro a d x b
    exact batch_iff.mp (a d (List.mem_range.mpr (Nat.lt_succ_of_le (limited b)))) _ b
  intro a d _
  exact batch_iff.mpr (a d)

theorem conjecture :
    HighwayConjecture ↔ ∀ n, ∃ fuel, level n fuel=true := by
  constructor
  · exact fun h _ => level_iff.mpr (fun _ _ g => direct h g.cap)
  intro a
  apply isolated_reduction.mpr
  rintro (_|d) x h
  · rw [singleton.mp h.1]
    exact ⟨12080,blank_standard.2⟩
  obtain ⟨n,g⟩ := find h
  exact level_iff.mp (a n) d x g

theorem batches :
    HighwayConjecture ↔ ∀ n d, ∃ fuel, batch n d fuel=true := by
  constructor
  · exact fun h _ _ => batch_iff.mpr (fun _ g => direct h g.cap)
  intro a
  exact conjecture.mpr (fun n => level_iff.mpr (fun d => batch_iff.mp (a n d)))

theorem failure :
    ¬HighwayConjecture ↔
      ∃ n d, d≤n ∧ ∃ xs∈layer n d, ∀ fuel, test fuel xs=false := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    apply h
    apply batches.mpr
    intro n d
    unfold batch
    rw [uniform test (fun _ _ _ l => later l)]
    intro xs a
    apply Classical.byContradiction
    intro b
    exact g ⟨n,d,limited (sound a).1,xs,a,fun k =>
      Bool.eq_false_iff.mpr (fun v => b ⟨k,v⟩)⟩
  rintro ⟨n,d,_,xs,a,b⟩ h
  obtain ⟨k,v⟩ := batches.mp h n d
  exact Bool.noConfusion ((b k).symm.trans (List.all_eq_true.mp v _ a))

#print axioms batch_later
#print axioms level_iff
#print axioms conjecture
#print axioms batches
#print axioms failure
end LangtonsAnt.Pigment.Slate
