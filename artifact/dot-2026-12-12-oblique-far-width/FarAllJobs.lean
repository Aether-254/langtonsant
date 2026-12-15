import FarJob000
import FarJob001
import FarJob002
import FarJob003
import FarJob004
import FarJob005
import FarJob006
import FarJob007
import FarJob008
import FarJob009
import FarJob010
import FarJob011
import FarJob012
import FarJob013
import FarJob014
import FarJob015
import FarJob016
import FarJob017
import FarJob018
import FarJob019
import FarJob020
import FarJob021
import FarJob022
import FarJob023
import FarJob024
import FarJob025
import FarJob026
import FarJob027
import FarJob028
import FarJob029
import FarJob030
import FarJob031
import FarJob032
import FarJob033
import FarJob034
import FarJob035
import FarJob036
import FarJob037
import FarJob038
import FarJob039
import FarJob040
import FarJob041
import FarJob042
import FarJob043
import FarJob044
import FarJob045
import FarJob046
import FarJob047
import FarJob048
import FarJob049
import FarJob050
import FarJob051
import FarJob052
import FarJob053
import FarJob054
import FarJob055
import FarJob056
import FarJob057
import FarJob058
import FarJob059
import FarJob060
import FarJob061
import FarJob062
import FarJob063
import FarJob064
import FarJob065
import FarJob066
import FarJob067
import FarJob068
import FarJob069
import FarJob070
import FarJob071
import FarJob072
import FarJob073
import FarJob074
import FarJob075
import FarJob076
import FarJob077
import FarJob078
import FarJob079
import FarJob080
import FarJob081
import FarJob082
import FarJob083
import FarJob084
import FarJob085
import FarJob086
import FarJob087
import FarJob088
import FarJob089
import FarJob090
import FarJob091
import FarJob092
import FarJob093
import FarJob094
import FarJob095
import FarJob096
import FarJob097
import FarJob098
import FarJob099
import FarJob100
import FarJob101
import FarJob102
import FarJob103
import FarJob104
import FarJob105
import FarJob106

namespace LangtonsAnt.RankPorts.Far
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem southTop_checked : southTopWork.good :=
  (d (b 1 (d (b 1 FarJob000 (d (b 2 FarJob001 (b 1 (d (b 1 (d (b 1 (d (d (b 1 FarJob002 FarJob003))) (d (b 1 (d (b 1 (d (b 5 (b 2 FarJob004 (b 1 FarJob005 (b 1 FarJob006 FarJob007))) FarJob008)) (d (b 7 (b 3 FarJob009 (b 2 (b 1 FarJob010 (d (b 2 FarJob011 FarJob012))) (b 1 FarJob013 FarJob014))) FarJob015)))) (d (b 1 (d (b 2 FarJob016 (b 1 FarJob017 (b 1 FarJob018 FarJob019)))) (b 1 (d (b 7 (b 3 FarJob020 (b 2 (b 1 FarJob021 FarJob022) FarJob023)) FarJob024)) (d (b 4 (b 2 FarJob025 (b 1 FarJob026 FarJob027)) (b 2 (b 1 FarJob028 FarJob029) FarJob030)))))))))) (d (b 1 (d (b 1 (d (b 1 (d (b 5 FarJob031 FarJob032)) FarJob033)) (d (b 3 (b 1 FarJob034 (b 1 FarJob035 (d (b 7 FarJob036 FarJob037)))) (b 2 FarJob038 FarJob039))))) (d (b 1 FarJob040 FarJob041)))))) (d (b 1 (d (b 1 (d (b 2 FarJob042 FarJob043)) (d (b 3 (b 1 FarJob044 FarJob045) (b 2 FarJob046 FarJob047))))) (d (b 1 (d (b 3 FarJob048 FarJob049)) FarJob050))))))))) (d (b 1 (d (b 2 (b 1 FarJob051 FarJob052) (b 1 FarJob053 (d (b 3 (b 1 (d (b 1 FarJob054 FarJob055)) FarJob056) (b 2 FarJob057 FarJob058)))))) (d (b 2 (b 1 FarJob059 FarJob060) (b 1 (d (b 3 FarJob061 FarJob062)) FarJob063)))))))

theorem southBottom_checked : southBottomWork.good :=
  (d (b 1 (d (b 1 FarJob064 (d (b 2 FarJob065 (b 1 FarJob066 FarJob067))))) (d (b 1 (d (b 2 FarJob068 (b 1 FarJob069 FarJob070))) FarJob071))))

theorem northBottom_checked : northBottomWork.good :=
  (d (b 1 (d (b 1 (d (b 1 FarJob072 (d (d (b 1 FarJob073 (d (b 2 (b 1 (d (b 1 (d (b 1 (d (b 1 FarJob074 FarJob075)) FarJob076)) (d (b 2 (b 1 (d (b 1 FarJob077 (d (b 4 FarJob078 (b 2 FarJob079 FarJob080))))) FarJob081) FarJob082)))) FarJob083) (b 1 FarJob084 (b 1 (d (b 6 (b 3 (b 1 FarJob085 FarJob086) FarJob087) FarJob088)) (d (b 4 (b 2 (b 1 FarJob089 FarJob090) FarJob091) FarJob092))))))))))) (d (b 2 FarJob093 (b 1 (d (d (b 1 FarJob094 (d (b 2 FarJob095 FarJob096))))) (d (b 1 FarJob097 (d (b 2 FarJob098 FarJob099))))))))) (d (b 1 FarJob100 (d (b 3 (b 1 (d (b 1 FarJob101 FarJob102)) FarJob103) (b 2 FarJob104 (b 1 FarJob105 FarJob106))))))))

end LangtonsAnt.RankPorts.Far
