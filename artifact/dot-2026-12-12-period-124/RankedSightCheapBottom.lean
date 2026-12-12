import RankedSight

/-! Mechanical partition of the conjunction only. The kernel checks
each leaf directly and internal nodes cover both halves. -/
namespace LangtonsAnt.RankPorts.Sight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => divide k x y
local notation "d " t:arg => descend (by decide +kernel) t
local notation "n " t:arg => node t

theorem sightCheapBottom :
    (Query.mk false true).verify 7 start = true :=
  (n (b 1 (d (n (b 8 (b 4 (b 2 (b 1 l (d (n (b 27 (b 13 (b 6 l l) l) (b 14 l l))))) (b 1 (d (n (b 27 (b 13 (b 6 l l) l) (b 14 l l)))) (d (n (b 84 (b 42 (b 21 (b 10 l (b 5 l l)) (b 10 l l)) (b 21 (b 10 l l) (b 10 l l))) (b 42 (b 21 (b 10 l l) (b 10 l l)) (b 21 (b 10 l l) (b 11 (b 5 l l) (b 5 l l))))))))) (b 2 l (b 1 l (d (n (b 14 (b 7 l l) (b 7 l l))))))) (b 4 (b 2 l (b 1 l (d (n (b 14 l (b 7 l l)))))) (b 2 l (b 1 l (d (n (b 4 (b 2 (b 1 (d (n (b 8 l l))) l) (b 1 l l)) (b 2 l l)))))))))) (b 1 (d (n (b 2 (b 1 (d (n (b 5 (b 2 (b 1 (d (n (b 24 (b 12 l l) (b 12 l l)))) l) (b 1 l l)) l))) l) (b 1 (d (n (b 1 (d (n (b 21 (b 10 l l) (b 10 (b 5 l l) (b 5 l (b 3 (b 1 (d (n (b 10 l l))) l) (b 1 l l))))))) (d (n (b 12 (b 6 l l) (b 6 (b 3 l (b 1 l (b 1 l (d (n (b 25 (b 12 l l) (b 13 l l))))))) (b 3 l (b 1 l (b 1 l (d l))))))))))) l)))) (d (n (b 2 (b 1 (d (n (b 5 (b 2 (b 1 (d (n (b 24 (b 12 l l) (b 12 l l)))) l) l) (b 2 l l)))) (d (n (b 1 (d (n (b 21 (b 10 l (b 5 l (b 3 (b 1 l (b 1 (d (n (b 10 l l))) l)) l))) (b 10 l (b 5 (b 2 l l) l))))) (d (n (b 12 (b 6 l (b 3 l (b 1 (d (n (b 25 (b 12 l l) (b 13 l l)))) l))) (b 6 l (b 3 l (b 1 l (b 1 l (d l)))))))))))) l))))))

end LangtonsAnt.RankPorts.Sight
