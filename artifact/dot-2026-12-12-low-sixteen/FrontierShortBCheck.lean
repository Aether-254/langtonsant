import FrontierShortBData

namespace LangtonsAnt.VirginCorner.Gate.ShortB

open LangtonsAnt.VirginCorner.Gate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok0 : Holds pred c0 :=
  leaf [0,6,18,24,30,774,786,798,3090,3096,3102,3858,3870]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok1 : Holds pred c1 :=
  leaf [0]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok2 : Holds pred c2 :=
  leaf [0,3,6,9,12,15,18,24,27,30]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok3 : Holds pred c3 :=
  leaf [0,3,6,9,12,15,18,24,27,30,3090,3096,3099,3102]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok4 : Holds pred c4 :=
  leaf [0,3,6,9,12,15,18,24,27,30]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem certified : Verified .short 1 masks := by
  exact ⟨by decide +kernel, (down (down ok0 ok1) (down ok2 (down ok3 ok4)))⟩

end LangtonsAnt.VirginCorner.Gate.ShortB
