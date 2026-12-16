import BasinGridRemote
import BasinOctCertified

/-!
# Eight-unit common-line pairs with no table hypothesis

The positions may be taken arbitrarily late, outside any given finite
list. No assertion of standardness, speed or transient length is needed.
-/
namespace LangtonsAnt.Basin.Grid

variable {s : State}

theorem eight_after (hf : FiniteSupport s.board) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ Wide (run s i).pos (run s j).pos :=
  after Oct.checked hf T

theorem eight_outside (hf : FiniteSupport s.board) (F : List Point) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ (run s i).pos∉F ∧ (run s j).pos∉F ∧
      ((run s i).pos.1=(run s j).pos.1 ∧
        8≤((run s j).pos.2-(run s i).pos.2).natAbs ∨
       (run s i).pos.2=(run s j).pos.2 ∧
        8≤((run s j).pos.1-(run s i).pos.1).natAbs) :=
  outside Oct.checked hf F T

end LangtonsAnt.Basin.Grid

#print axioms LangtonsAnt.Basin.Grid.eight_after
#print axioms LangtonsAnt.Basin.Grid.eight_outside
