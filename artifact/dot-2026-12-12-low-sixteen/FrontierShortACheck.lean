import FrontierShortAData

namespace LangtonsAnt.VirginCorner.Gate.ShortA

open LangtonsAnt.VirginCorner.Gate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok0 : Holds pred c0 :=
  leaf [0,3,9,12,15,33,36,39,45,48,51,57,60,63,387,393,
     399,417,423,429,435,441,447,1185,1191,1197,1545,1548,1551,1569,1572,1575,
     1581,1593,1596,1599,1929,1935,1953,1959,1965,1977,1983]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok1 : Holds pred c1 :=
  leaf [0,6,12,744,768,780,792,1548]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok2 : Holds pred c2 :=
  leaf [0,3,6,9,12,15,18,24,27,30,33,36,39,45,48,51,
     54,57,60,63]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ok3 : Holds pred c3 :=
  leaf [0,12,192,198,204,1548]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem certified : Verified .short 0 masks := by
  exact ⟨by decide +kernel, (down (down ok0 ok1) (down ok2 ok3))⟩

end LangtonsAnt.VirginCorner.Gate.ShortA
