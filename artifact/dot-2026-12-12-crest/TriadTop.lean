import TriadJob000
import TriadJob001
import TriadJob002
import TriadJob003
import TriadJob004
import TriadJob005
import TriadJob006
import TriadJob007
import TriadJob008
import TriadJob009
import TriadJob010
import TriadJob011
import TriadJob012
import TriadJob013
import TriadJob014
import TriadJob015
import TriadJob016
import TriadJob017
import TriadJob018
import TriadJob019
import TriadJob020
import TriadJob021
import TriadJob022
import TriadJob023
import TriadJob024
import TriadJob025
import TriadJob026
import TriadJob027
import TriadJob028
import TriadJob029
import TriadJob030
import TriadJob031
import TriadJob032
import TriadJob033
import TriadJob034
import TriadJob035
import TriadJob036
import TriadJob037
import TriadJob038
import TriadJob039
import TriadJob040
import TriadJob041
import TriadJob042

namespace LangtonsAnt.RankPorts.Triad
open Packed
set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => Work.join k x y
local notation "d " t:arg => Work.dive (by decide +kernel) (by decide +kernel) t

theorem top_checked : topWork.good :=
  (b 1 (d (b 32 (b 16 (b 8 (b 4 TriadJob000 (b 2 TriadJob001 TriadJob002)) (b 4 TriadJob003 TriadJob004)) (b 8 (b 4 TriadJob005 TriadJob006) TriadJob007)) (b 16 (b 8 (b 4 TriadJob008 TriadJob009) TriadJob010) TriadJob011))) (b 1 (d (b 8 (b 4 (b 2 (b 1 TriadJob012 (d (b 70 TriadJob013 TriadJob014))) (b 1 TriadJob015 (d (b 14 TriadJob016 (b 7 TriadJob017 TriadJob018))))) (b 2 TriadJob019 TriadJob020)) (b 4 (b 2 TriadJob021 (b 1 TriadJob022 (d (b 4 TriadJob023 TriadJob024)))) (b 2 TriadJob025 (b 1 TriadJob026 (d (b 2 TriadJob027 (b 1 (d (b 8 TriadJob028 (b 4 TriadJob029 TriadJob030))) TriadJob031)))))))) (d (b 2 (b 1 (d (b 4 (b 2 TriadJob032 TriadJob033) TriadJob034)) (d (b 2 TriadJob035 (b 1 (d (b 48 (b 24 TriadJob036 (b 12 TriadJob037 (b 6 TriadJob038 TriadJob039))) TriadJob040)) TriadJob041)))) TriadJob042))))

end LangtonsAnt.RankPorts.Triad
