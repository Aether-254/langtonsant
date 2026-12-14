import FourteenPattern

namespace LangtonsAnt.Fourteen.Table

def westExample : Pattern := ⟨4,1,2,5,16,16,16,0,0⟩
def seedExample : Pattern := ⟨4,2,2,15,24,8,24,1,4⟩
def seedTape : Nat := 0x368 + (0x3c8 <<< 15) + (0xec0 <<< 30)

theorem west_example_valid :
    westExample.valid=true ∧ westExample.fits 16 4 1=true ∧
      replay 2 16 4 1=Outcome.west 0 5 := by
  decide +kernel

theorem seed_example_valid :
    seedExample.valid=true ∧ seedExample.fits seedTape 4 2=true ∧
      replay 3 seedTape 4 2=Outcome.seed := by
  decide +kernel

#print axioms west_example_valid
#print axioms seed_example_valid
end LangtonsAnt.Fourteen.Table
