import AmberBatch000
import AmberBatch008
import AmberBatch016
import AmberBatch024
import AmberBatch032
import AmberBatch040
import AmberBatch048
import AmberBatch056
import AmberBatch062
import AmberBatch070
import AmberBatch076
import AmberBatch082
import AmberBatch086
import AmberBatch094
import AmberBatch099
import AmberBatch105
import AmberBatch113
import AmberBatch121
import AmberBatch129
import AmberBatch136
import AmberBatch142
import AmberBatch150
import AmberBatch158
import AmberBatch164
import AmberBatch172
import AmberBatch180
import AmberBatch187
import AmberBatch193
import AmberBatch199
import AmberBatch206
import AmberBatch213

namespace LangtonsAnt.RankPorts.TwinWall.Amber
open ChartWork
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem upper_checked : ramp.work.good :=
  (b 1 (d (b 8 (b 4 (b 2 (b 1 AmberJob000 (d (b 38 AmberJob001 (b 19 AmberJob002 (b 10 AmberJob003 (b 5 AmberJob004 (b 2 AmberJob005 (b 1 AmberJob006 (b 1 AmberJob007 (d (b 3 (b 1 (d (b 28 AmberJob008 AmberJob009)) AmberJob010) (b 1 AmberJob011 (b 1 (d (b 49 (b 24 AmberJob012 AmberJob013) (b 25 AmberJob014 AmberJob015))) AmberJob016))))))))))))) (b 1 (d (b 38 AmberJob017 (b 19 AmberJob018 (b 10 AmberJob019 (b 5 AmberJob020 (b 2 AmberJob021 (b 1 AmberJob022 (b 1 AmberJob023 (d (b 3 (b 1 (d (b 28 AmberJob024 AmberJob025)) AmberJob026) (b 1 (d (b 49 (b 24 AmberJob027 AmberJob028) (b 25 AmberJob029 AmberJob030))) AmberJob031))))))))))) AmberJob032)) (b 2 (b 1 AmberJob033 (d (b 5 AmberJob034 (b 2 AmberJob035 (b 1 AmberJob036 (b 1 AmberJob037 (d (b 6 AmberJob038 (b 3 AmberJob039 (b 1 AmberJob040 AmberJob041)))))))))) (b 1 (d (b 4 (b 2 AmberJob042 AmberJob043) AmberJob044)) AmberJob045))) (b 4 (b 2 (b 1 AmberJob046 (d (b 4 AmberJob047 AmberJob048))) (b 1 (d (b 5 AmberJob049 (b 2 AmberJob050 (b 1 AmberJob051 (b 1 AmberJob052 (d (b 6 AmberJob053 (b 3 AmberJob054 AmberJob055)))))))) AmberJob056)) AmberJob057))) (d (b 2 (b 1 (d (b 5 (b 2 (b 1 AmberJob058 (d (b 72 (b 36 AmberJob059 AmberJob060) (b 36 AmberJob061 (b 18 AmberJob062 AmberJob063))))) (b 1 AmberJob064 (b 1 (d (b 18 AmberJob065 AmberJob066)) (d (b 2 (b 1 (d (b 169 (b 84 (b 42 (b 21 AmberJob067 AmberJob068) (b 21 AmberJob069 AmberJob070)) (b 42 (b 21 AmberJob071 AmberJob072) (b 21 AmberJob073 AmberJob074))) (b 84 (b 42 (b 21 AmberJob075 AmberJob076) (b 21 AmberJob077 AmberJob078)) (b 42 (b 21 AmberJob079 AmberJob080) AmberJob081)))) AmberJob082) (b 1 (d (b 35 AmberJob083 AmberJob084)) (d (b 36 AmberJob085 AmberJob086)))))))) (b 2 (b 1 AmberJob087 (d (b 18 AmberJob088 (b 9 AmberJob089 AmberJob090)))) (b 1 AmberJob091 (b 1 (d (b 12 AmberJob092 (b 6 AmberJob093 (b 3 AmberJob094 AmberJob095)))) (d (b 2 (b 1 (d (b 109 (b 54 (b 27 AmberJob096 AmberJob097) (b 27 AmberJob098 (b 14 AmberJob099 (b 7 AmberJob100 (b 3 AmberJob101 AmberJob102))))) (b 55 (b 27 AmberJob103 AmberJob104) (b 27 AmberJob105 (b 14 (b 7 (b 3 AmberJob106 (b 2 (b 1 (d (b 7 AmberJob107 (b 4 AmberJob108 (b 2 (b 1 (d (b 19 AmberJob109 (b 9 AmberJob110 (b 5 (b 2 AmberJob111 (b 1 AmberJob112 (b 1 AmberJob113 (d (b 2 (b 1 AmberJob114 AmberJob115) (b 1 AmberJob116 (d (b 1 AmberJob117 (b 1 (d (b 64 (b 32 AmberJob118 AmberJob119) AmberJob120)) AmberJob121))))))))) AmberJob122)))) (d (b 5 AmberJob123 (b 3 AmberJob124 (b 1 AmberJob125 (b 1 AmberJob126 (d (b 1 AmberJob127 (d (b 2 (b 1 (d (b 60 (b 30 AmberJob128 AmberJob129) (b 30 AmberJob130 AmberJob131))) AmberJob132) (b 1 (d (b 108 (b 54 (b 27 AmberJob133 AmberJob134) (b 27 AmberJob135 AmberJob136)) (b 54 (b 27 AmberJob137 AmberJob138) (b 27 AmberJob139 AmberJob140)))) AmberJob141))))))))))) AmberJob142)))) AmberJob143) AmberJob144)) AmberJob145) AmberJob146))))) (d (b 9 (b 4 AmberJob147 (b 2 AmberJob148 AmberJob149)) AmberJob150))) (b 1 (d (b 39 (b 19 (b 9 AmberJob151 (b 5 AmberJob152 AmberJob153)) (b 10 (b 5 (b 2 AmberJob154 (b 1 AmberJob155 AmberJob156)) (b 2 AmberJob157 AmberJob158)) AmberJob159)) (b 19 (b 9 AmberJob160 (b 5 (b 2 AmberJob161 (b 1 (d (b 28 AmberJob162 AmberJob163)) AmberJob164)) (b 2 (b 1 (d (b 32 AmberJob165 AmberJob166)) AmberJob167) AmberJob168))) (b 10 AmberJob169 (b 5 AmberJob170 (b 2 AmberJob171 (b 1 AmberJob172 (b 1 AmberJob173 (d (b 2 AmberJob174 AmberJob175)))))))))) (d (b 9 (b 4 (b 2 AmberJob176 (b 1 AmberJob177 (d (b 58 (b 29 AmberJob178 AmberJob179) (b 29 AmberJob180 AmberJob181))))) (b 2 (b 1 AmberJob182 (d (b 52 (b 26 AmberJob183 AmberJob184) (b 26 AmberJob185 AmberJob186)))) (b 1 (d (b 27 AmberJob187 AmberJob188)) (b 1 (d (b 189 (b 94 (b 47 (b 23 AmberJob189 AmberJob190) (b 23 AmberJob191 AmberJob192)) (b 47 (b 23 AmberJob193 AmberJob194) (b 24 AmberJob195 AmberJob196))) (b 95 (b 47 (b 23 AmberJob197 AmberJob198) (b 24 AmberJob199 AmberJob200)) (b 47 (b 23 AmberJob201 AmberJob202) (b 24 AmberJob203 AmberJob204))))) AmberJob205)))) AmberJob206)))))))))) (d (b 1 (d (b 12 AmberJob207 AmberJob208)) (d (b 12 (b 6 (b 3 (b 1 AmberJob209 (b 1 (d (b 22 AmberJob210 AmberJob211)) AmberJob212)) AmberJob213) AmberJob214) AmberJob215))))) AmberJob216)))

end LangtonsAnt.RankPorts.TwinWall.Amber
