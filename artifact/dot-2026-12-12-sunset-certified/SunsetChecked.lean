import SunsetBatch000
import SunsetBatch008
import SunsetBatch016
import SunsetBatch024
import SunsetBatch032
import SunsetBatch039
import SunsetBatch046
import SunsetBatch054
import SunsetBatch061
import SunsetBatch069
import SunsetBatch077
import SunsetBatch084
import SunsetBatch092

namespace LangtonsAnt.RankPorts.TwinWall.Sunset
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem upper_checked : upperSweep.work.good :=
  (b 1 (d (b 8 (b 4 (b 2 (b 1 SunsetJob000 (d (b 25 SunsetJob001 (b 12 SunsetJob002 (b 6 SunsetJob003 (b 3 SunsetJob004 (b 2 SunsetJob005 (b 1 SunsetJob006 (d (b 2 SunsetJob007 (b 1 SunsetJob008 SunsetJob009))))))))))) (b 1 (d (b 25 SunsetJob010 (b 12 SunsetJob011 (b 6 SunsetJob012 (b 3 SunsetJob013 (b 2 SunsetJob014 (b 1 SunsetJob015 (d (b 2 SunsetJob016 SunsetJob017))))))))) SunsetJob018)) (b 2 (b 1 SunsetJob019 (d (b 5 SunsetJob020 (b 2 SunsetJob021 SunsetJob022)))) SunsetJob023)) (b 4 (b 2 SunsetJob024 (b 1 (d (b 5 SunsetJob025 (b 2 SunsetJob026 SunsetJob027))) SunsetJob028)) SunsetJob029))) (d (b 2 (b 1 (d (b 5 (b 2 (b 1 SunsetJob030 SunsetJob031) (b 1 SunsetJob032 (b 1 SunsetJob033 (d (b 2 SunsetJob034 (b 1 SunsetJob035 (d (b 26 SunsetJob036 SunsetJob037)))))))) (b 2 (b 1 SunsetJob038 (d (b 18 SunsetJob039 SunsetJob040))) (b 1 SunsetJob041 (b 1 (d (b 12 SunsetJob042 (b 6 SunsetJob043 SunsetJob044))) (d (b 2 (b 1 (d (b 48 (b 24 SunsetJob045 SunsetJob046) (b 24 (b 12 SunsetJob047 (b 6 SunsetJob048 (b 3 SunsetJob049 (b 1 SunsetJob050 (b 1 SunsetJob051 (d (b 7 SunsetJob052 SunsetJob053))))))) SunsetJob054))) SunsetJob055) (b 1 (d (b 29 SunsetJob056 (b 14 (b 7 SunsetJob057 SunsetJob058) (b 7 (b 3 SunsetJob059 SunsetJob060) SunsetJob061)))) (d (b 8 SunsetJob062 SunsetJob063)))))))))) (d (b 1 SunsetJob064 (d (b 12 (b 6 SunsetJob065 SunsetJob066) SunsetJob067))))) SunsetJob068)))

theorem lower_checked : lowerProbe.work.good :=
  (b 1 (d (b 8 (b 4 (b 2 SunsetJob069 (b 1 SunsetJob070 (d (b 54 (b 27 SunsetJob071 SunsetJob072) (b 27 SunsetJob073 SunsetJob074))))) (b 2 SunsetJob075 (b 1 SunsetJob076 SunsetJob077))) (b 4 (b 2 SunsetJob078 (b 1 SunsetJob079 SunsetJob080)) SunsetJob081))) (d (b 2 (b 1 SunsetJob082 (d (b 1 (d (b 19 (b 9 SunsetJob083 (b 5 SunsetJob084 SunsetJob085)) (b 9 SunsetJob086 SunsetJob087))) (d (b 12 (b 6 SunsetJob088 (b 3 SunsetJob089 (b 1 (d (b 25 SunsetJob090 SunsetJob091)) SunsetJob092))) (b 6 SunsetJob093 (b 3 SunsetJob094 (b 1 SunsetJob095 (b 1 SunsetJob096 (d SunsetJob097)))))))))) SunsetJob098)))

end LangtonsAnt.RankPorts.TwinWall.Sunset
