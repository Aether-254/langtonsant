import EdgeSlots
import EdgeSafe2
import EdgeSafe3
import EdgeSafe4
import EdgeSafe5

namespace LangtonsAnt.Oblique.Flow

theorem checked : Budgets :=
  ⟨⟨_,_,Roof.safe2⟩,⟨_,_,Roof.safe3⟩,⟨_,_,Roof.safe4⟩,⟨_,_,Roof.safe5⟩⟩

#print axioms Roof.safe2
#print axioms Roof.safe3
#print axioms Roof.safe4
#print axioms Roof.safe5
#print axioms Roof.Safe.edge
#print axioms checked
end LangtonsAnt.Oblique.Flow
