import Layer136Batch022
import Layer136Batch027
import Layer136Batch028
import Layer136Batch029
import Layer136Batch047
import Layer136Batch048
import Layer136Batch049
import Layer136Batch050
import Layer136Batch051
import Layer136Batch068
import Layer136Batch069
import Layer136Batch096
import Layer136Batch097
import Layer136Batch098
import Layer136Batch099
import Layer136Batch100
import Layer136Batch113
import Layer136Batch114
import Layer136Batch115
import Layer136Batch157
import Layer136Batch158
import Layer136Batch159
import Layer136Batch160
import Layer136Batch215
import Layer136Batch216
import Layer136Batch217
import Layer136Batch232

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem root_small136_upper_good : p136_2.good :=
  (b 1 (d (b 8 (b 4 (b 2 (b 1 Exact136SmallJob622 (d (b 38 Exact136SmallJob623 (b 19 Exact136SmallJob624 (b 10 Exact136SmallJob625 (b 5 Exact136SmallJob626 Exact136SmallJob627)))))) (b 1 (d (b 38 Exact136SmallJob628 (b 19 Exact136SmallJob629 (b 10 Exact136SmallJob630 Exact136SmallJob631)))) Exact136SmallJob632)) (b 2 Exact136SmallJob633 Exact136SmallJob634)) (b 4 (b 2 Exact136SmallJob635 Exact136SmallJob636) Exact136SmallJob637))) (d (b 2 (b 1 (d (b 5 (b 2 (b 1 Exact136SmallJob638 (d (b 72 Exact136SmallJob639 Exact136SmallJob640))) (b 1 Exact136SmallJob641 (b 1 Exact136SmallJob642 (d (b 2 Exact136SmallJob643 (b 1 Exact136SmallJob644 Exact136SmallJob645)))))) (b 2 Exact136SmallJob646 (b 1 Exact136SmallJob647 (b 1 Exact136SmallJob648 (d (b 2 (b 1 (d (b 48 (b 24 Exact136SmallJob649 Exact136SmallJob650) (b 24 (b 12 Exact136SmallJob651 (b 6 Exact136SmallJob652 (b 3 Exact136SmallJob653 (b 1 Exact136SmallJob654 (b 1 Exact136SmallJob655 (d (b 7 Exact136SmallJob656 (b 4 Exact136SmallJob657 (b 2 (b 1 (d (b 12 Exact136SmallJob658 (b 6 (b 3 Exact136SmallJob659 (b 1 Exact136SmallJob660 (b 1 Exact136SmallJob661 (d (b 12 Exact136SmallJob662 (b 6 Exact136SmallJob663 (b 3 Exact136SmallJob664 (b 1 Exact136SmallJob665 (b 1 Exact136SmallJob666 (d (b 2 (b 1 (d (b 49 Exact136SmallJob667 Exact136SmallJob668)) Exact136SmallJob669) Exact136SmallJob670))))))))))) Exact136SmallJob671))) (d (b 9 Exact136SmallJob672 (b 4 Exact136SmallJob673 (b 2 Exact136SmallJob674 (b 1 Exact136SmallJob675 (b 1 (d (b 2 Exact136SmallJob676 (b 1 Exact136SmallJob677 Exact136SmallJob678))) Exact136SmallJob679))))))) (b 1 Exact136SmallJob680 (d (b 4 Exact136SmallJob681 (b 2 Exact136SmallJob682 (b 1 Exact136SmallJob683 Exact136SmallJob684)))))))))))))) Exact136SmallJob685))) Exact136SmallJob686) (b 1 (d (b 29 Exact136SmallJob687 (b 14 Exact136SmallJob688 (b 7 Exact136SmallJob689 (b 4 Exact136SmallJob690 (b 2 Exact136SmallJob691 (b 1 Exact136SmallJob692 (d (b 2 Exact136SmallJob693 Exact136SmallJob694))))))))) (d (b 8 Exact136SmallJob695 Exact136SmallJob696)))))))))) (d (b 1 Exact136SmallJob697 Exact136SmallJob698))) Exact136SmallJob699)))

end LangtonsAnt.RankPorts.ChartWork
