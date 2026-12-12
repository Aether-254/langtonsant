import StripFourInkScan

namespace LangtonsAnt.StripFour.Tariff.Ink

set_option maxHeartbeats 10000000 in
private theorem tested_00 : ∀ c d : Bool, signs false ⟨false,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem tested_01 : ∀ c d : Bool, signs false ⟨false,true,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem tested_10 : ∀ c d : Bool, signs false ⟨true,false,c,d⟩=true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem tested_11 : ∀ c d : Bool, signs false ⟨true,true,c,d⟩=true := by
  decide +kernel

theorem checked_false (a b c d : Bool) : signs false ⟨a,b,c,d⟩=true := by
  cases a <;> cases b
  · exact tested_00 c d
  · exact tested_01 c d
  · exact tested_10 c d
  · exact tested_11 c d

end LangtonsAnt.StripFour.Tariff.Ink
