import RippleSharp
import RippleTail
import RippleComplement

/-! # One-bit observations: decoding up to the left endpoint -/
namespace LangtonsAnt.Ripple

/-- The proposed key decodes to a genuine read stream on some finite board. -/
def Candidate (bits : Nat → Bool) (k : Bool) :=
  ∃ a : State, FiniteSupport a.board ∧ ∀ n, readColor a n=(delta bits n ^^ k)

theorem single {bits : Nat → Bool} {k l : Bool} (hk : Candidate bits k)
    (hl : Candidate bits l) : k=l := by
  obtain ⟨a,ha,h₁⟩ := hk
  obtain ⟨b,hb,h₂⟩ := hl
  obtain ⟨i,hi⟩ := common_read ha hb
  rw [h₁,h₂] at hi
  cases he : delta bits i <;> simpa [he] using hi

theorem candidate (s : State) (hf : FiniteSupport s.board) (T : Nat) (k : Bool) :
    Candidate (fun n => signal s (T+n)) k ↔ k=key s := by
  have hc : Candidate (fun n => signal s (T+n)) (key s) := by
    refine ⟨run s (T+1),finiteSupport_run _ hf _,?_⟩
    intro i
    have hr : readColor (run s (T+1)) i=readColor s (T+i+1) := by
      rw [readColor,← run_add,show T+1+i=T+i+1 by omega]
      rfl
    rw [hr,read,delta,Nat.add_assoc]
  exact ⟨fun h => single h hc,fun he => he.symm ▸ hc⟩

end LangtonsAnt.Ripple
