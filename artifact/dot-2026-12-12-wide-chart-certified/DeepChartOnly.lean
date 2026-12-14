import DeepJob000
import DeepJob001
import DeepJob002
import DeepJob003
import DeepJob004
import DeepJob005
import DeepJob006
import DeepJob007
import DeepJob008
import DeepJob009
import DeepJob010
import DeepJob011
import DeepJob012
import DeepJob013
import DeepJob014
import DeepJob015
import DeepJob016
import DeepJob017
import DeepJob018
import DeepJob019
import DeepJob020
import DeepJob021
import DeepJob022
import DeepJob023
import DeepJob024
import DeepJob025
import DeepJob026
import DeepJob027
import DeepJob028
import DeepJob029
import DeepJob030
import DeepJob031
import DeepJob032
import DeepJob033
import DeepJob034
import DeepJob035
import DeepJob036
import DeepJob037
import DeepJob038
import DeepJob039
import DeepJob040
import DeepJob041
import DeepJob042
import DeepJob043
import DeepJob044
import DeepJob045
import DeepJob046
import DeepJob047
import DeepJob048
import DeepJob049
import DeepJob050
import DeepJob051
import DeepJob052
import DeepJob053
import DeepJob054
import DeepJob055
import DeepJob056
import DeepJob057
import DeepJob058
import DeepJob059
import DeepJob060
import DeepJob061
import DeepJob062
import DeepJob063
import DeepJob064

namespace LangtonsAnt.RankPorts.ChartWork
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem deep_chart_root_good : r0.good :=
  (b 1 (d (b 8 (b 4 (b 2 (b 1 DeepJob000 (d (b 38 DeepJob001 (b 19 DeepJob002 DeepJob003)))) (b 1 (d (b 38 DeepJob004 (b 19 DeepJob005 DeepJob006))) DeepJob007)) (b 2 (b 1 DeepJob008 (d (b 5 DeepJob009 (b 2 DeepJob010 DeepJob011)))) (b 1 (d (b 4 (b 2 DeepJob012 DeepJob013) DeepJob014)) DeepJob015))) (b 4 (b 2 (b 1 DeepJob016 (d (b 4 DeepJob017 DeepJob018))) (b 1 (d (b 5 DeepJob019 (b 2 DeepJob020 (b 1 DeepJob021 DeepJob022)))) DeepJob023)) DeepJob024))) (b 1 (d (b 2 (b 1 (d (b 5 (b 2 (b 1 DeepJob025 (d (b 108 DeepJob026 DeepJob027))) DeepJob028) (b 2 DeepJob029 (b 1 DeepJob030 (b 1 (d (b 2 (b 1 (d (b 119 DeepJob031 DeepJob032)) DeepJob033) (b 1 DeepJob034 DeepJob035))) (d (b 2 (b 1 (d (b 162 DeepJob036 DeepJob037)) DeepJob038) DeepJob039))))))) DeepJob040) (b 1 (d (b 1 DeepJob041 DeepJob042)) DeepJob043))) (d (b 2 (b 1 (d (b 5 (b 2 (b 1 DeepJob044 (d (b 108 DeepJob045 DeepJob046))) (b 1 DeepJob047 (b 1 DeepJob048 (d (b 2 (b 1 (d (b 119 DeepJob049 DeepJob050)) DeepJob051) (b 1 DeepJob052 DeepJob053)))))) (b 2 DeepJob054 (b 1 DeepJob055 (b 1 DeepJob056 (d (b 2 (b 1 (d (b 162 DeepJob057 DeepJob058)) DeepJob059) (b 1 DeepJob060 DeepJob061)))))))) (d (b 1 DeepJob062 DeepJob063))) DeepJob064))))

end LangtonsAnt.RankPorts.ChartWork
