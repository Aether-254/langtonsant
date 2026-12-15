import CyanBatch000
import CyanBatch007
import CyanBatch015
import CyanBatch022
import CyanBatch030
import CyanBatch038
import CyanBatch044
import CyanJob048
import CyanBatch049

namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem upper_checked : (upper 34).work.good :=
  (b 1 (d (b 8 (b 4 (b 2 (b 1 CyanJob000 (d (b 25 CyanJob001 CyanJob002))) (b 1 (d (b 25 CyanJob003 CyanJob004)) CyanJob005)) (b 2 CyanJob006 CyanJob007)) (b 4 (b 2 CyanJob008 CyanJob009) CyanJob010))) (d (b 2 (b 1 (d (b 5 (b 2 CyanJob011 (b 1 CyanJob012 (b 1 CyanJob013 (d (b 2 CyanJob014 (b 1 CyanJob015 (d (b 26 CyanJob016 CyanJob017)))))))) (b 2 CyanJob018 (b 1 CyanJob019 (b 1 CyanJob020 (d (b 2 (b 1 (d (b 48 (b 24 CyanJob021 CyanJob022) (b 24 (b 12 CyanJob023 (b 6 CyanJob024 (b 3 CyanJob025 (b 1 CyanJob026 (b 1 CyanJob027 (d (b 2 (b 1 CyanJob028 (d (b 3 CyanJob029 (b 2 CyanJob030 (b 1 CyanJob031 (d (d (b 2 CyanJob032 (b 1 (d (b 31 CyanJob033 CyanJob034)) CyanJob035))))))))) CyanJob036))))))) CyanJob037))) CyanJob038) (b 1 (d (b 19 CyanJob039 (b 9 CyanJob040 CyanJob041))) CyanJob042)))))))) (d (b 1 CyanJob043 (d (b 12 (b 6 CyanJob044 CyanJob045) CyanJob046))))) CyanJob047)))

theorem six_checked : six.work.good :=
  CyanJob048

theorem seven_checked : seven.work.good :=
  (b 1 CyanJob049 CyanJob050)

end LangtonsAnt.RankPorts.TwinWall.Cyan
