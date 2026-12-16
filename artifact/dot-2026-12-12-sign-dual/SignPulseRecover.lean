import SignPulseLabels

/-!
# Executable phase decoder

The search takes only the two natural delays, their spacing, and
the required auxiliary residue (always zero at a good spacing).
Invalid inputs return none.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def Match (g x y r i : Nat) : Prop :=
  lag i=x ∧ lag (i+g)=y ∧ tag g i=r

instance (g x y r i : Nat) : Decidable (Match g x y r i) := by
  unfold Match;infer_instance

def recover (g x y r : Nat) : Option Nat :=
  (List.range 104).find? fun i => decide (Match g x y r i)

variable {g x y r i : Nat}

theorem correct : recover g x y r=some i ↔ i<104 ∧ Match g x y r i := by
  rw [recover,List.find?_range_eq_some,List.mem_range,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.2.1,h.1⟩
  rintro ⟨hi,he⟩
  refine ⟨he,hi,?_⟩
  intro j hj
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  intro hh
  exact (distinguished hj hi ⟨hh.1.trans he.1.symm,hh.2.1.trans he.2.1.symm⟩
    (hh.2.2.trans he.2.2.symm))

theorem invalid : recover g x y r=none ↔ ∀ i, i<104 → ¬Match g x y r i := by
  simp only [recover,List.find?_range_eq_none,Bool.not_eq_true',decide_eq_false_iff_not]

theorem actual (g n : Nat) :
    recover g (lag n) (lag (n+g)) (tag g (n%104))=some (n%104) := by
  refine correct.mpr ⟨by omega,mod_lag n,?_,rfl⟩
  unfold lag
  rw [show (n%104+g)%104=(n+g)%104 by omega]

theorem no_tag (hg : ¬Bad (g%104)) (i : Nat) : tag g i=0 := by
  have hn : ¬Triple (g%104) := by unfold Triple Bad at *;omega
  simp [tag,cap,hg,hn]
  omega

theorem plain (hg : ¬Bad (g%104)) (n : Nat) :
    recover g (lag n) (lag (n+g)) 0=some (n%104) := by
  simpa only [no_tag hg] using actual g n

theorem skip (n : Nat) :
    recover 2 (lag n) (lag (n+2)) 0=some (n%104) := plain (by decide) n

end LangtonsAnt.SignTrace.Pulse.Decode
