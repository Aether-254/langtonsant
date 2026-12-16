import BasinConeGate80
import BasinConeGate81
import BasinConeReport

/-! Two signed edge tables, with no remaining table premise. -/
namespace LangtonsAnt.Basin.Cone

theorem lower_checked : Closed 8 false := ⟨T80.index,T80.zero,T80.complete⟩
theorem upper_checked : Closed 8 true := ⟨T81.index,T81.zero,T81.complete⟩

theorem checked : Checked := by
  intro q
  cases q
  · exact lower_checked
  · exact upper_checked

theorem western_predecessor : Law := signed lower_checked upper_checked

variable {s : State}

theorem after (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Pair (run s i).pos (run s j).pos :=
  Checked.after checked hf T

theorem outside (hf : FiniteSupport s.board) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      Pair (run s i).pos (run s j).pos :=
  Checked.outside checked hf F T

end LangtonsAnt.Basin.Cone
