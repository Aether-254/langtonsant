import DelayScan

/-! Mechanical partition of the conjunction only. The kernel checks
each leaf directly and internal nodes cover both halves. -/
namespace LangtonsAnt.RankPorts.Delay
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => divide k x y
local notation "d " t:arg => descend (by decide +kernel) t
local notation "n " t:arg => node t

theorem delayNorthBottom :
    (Query.mk 134 false false 3).verify 16 (start 30) = true :=
  (n (d (n (b 1 (d (n (b 1 (d (n (b 1 l (d (n (d (n (b 1 l (d (n (b 2 (b 1 (d (n (b 1 (d (n (b 1 (d (n (b 1 (d (n (b 4 (b 2 (b 1 l l) l) (b 2 (b 1 l (d (n (b 5 l l)))) (b 1 l l))))) (d (n (b 2 (b 1 l (d (n (b 4 l l)))) l)))))) (d (n (b 1 (d (n (b 2 l l))) l)))))) (d (n (b 1 (d (n (b 1 l (d (n (b 4 (b 2 (b 1 (d (n (d (n (b 1 l l))))) l) (b 1 (d (n (b 2 l l))) l)) (b 2 l (b 1 l (b 1 (d (n (b 4 (b 2 (b 1 (d (n (b 3 l (b 2 l l)))) (d (n (b 2 l l)))) (b 1 (d (n (b 3 l (b 2 l (b 1 l l))))) (d (n (b 2 l l))))) l))) l))))))))) (b 1 l l))))))) l) (b 1 l (b 1 (d (n (b 4 (b 2 (b 1 (d (n (b 3 l (b 2 (b 1 (d (n l)) (d (n (b 3 (b 1 l l) l)))) (b 1 (d (n (b 8 (b 4 l l) (b 4 l l)))) l))))) (d (n (b 5 (b 2 l (b 1 l (b 1 (d (n (b 4 l l))) (d (n (b 4 l l)))))) (b 3 (b 1 (d (n (b 4 l l))) (b 1 (d (n (b 5 (b 2 l l) l))) (d (n (b 8 (b 4 l l) (b 4 l l)))))) (b 1 (d (n (b 8 (b 4 l l) (b 4 l l)))) (b 1 l (d l)))))))) l) (b 2 (b 1 l (d (n (b 1 l (b 1 l l))))) (b 1 (d (n (b 1 l l))) (b 1 (d (n (b 2 (b 1 l l) (b 1 (d l) (d (n (b 3 l l))))))) (d (n (b 1 l (b 1 l l)))))))))) (d (n (b 3 (b 1 (d (n (b 5 (b 2 l (b 1 l (b 1 (d l) (d (n (b 5 l l)))))) (b 3 (b 1 (d (n (b 3 l l))) (b 1 (d (n (b 5 l l))) (d (n (b 5 l l))))) (b 1 (d (n (b 8 (b 4 l l) (b 4 l l)))) (b 1 l (d l))))))) (b 1 (d (n (b 4 (b 2 l (b 1 l l)) (b 2 (b 1 l l) (b 1 l (b 1 (d l) l)))))) l)) (b 1 l (b 1 (d (n (b 2 l (b 1 (d (n (b 2 l l))) (d (n (b 3 l l))))))) (d (n (b 2 l (b 1 l l)))))))))))))))))))))) (d (n (b 2 (b 1 l (d (n (d (n (b 3 l (b 2 (b 1 l l) (b 1 l (d (n (b 2 l (b 1 l (d (n (b 2 l l))))))))))))))) (b 1 (d (n (d (n (b 1 (d (n (b 1 (d (n (b 3 (b 1 (d (n (d l))) l) (b 1 l (b 1 (d (n (b 1 l (b 1 l (d l))))) (d (n (b 1 l l)))))))) (d (n (b 2 l l)))))) (d (n (b 2 (b 1 (d (n (b 1 (d l) (d (n (b 1 (d (n (b 1 (d (n (b 3 l (b 2 l (b 1 l l))))) l))) l)))))) l) (b 1 l (b 1 l (d (n (b 3 (b 1 (d (n (b 3 l (b 2 l l)))) l) (b 1 l l)))))))))))))) (d (n (b 1 (d (n (b 1 (d l) (d (n (b 5 (b 2 l l) (b 3 (b 1 l l) l))))))) (d (n (b 2 (b 1 l l) (b 1 (d (n (b 2 l (b 1 l (b 1 l (d (n (b 4 l l)))))))) (b 1 (d (n (b 5 (b 2 l (b 1 l (b 1 l l))) (b 3 l l)))) (d (n (b 3 (b 1 l l) (b 2 (b 1 l l) (b 1 (d (n (b 3 l l))) l)))))))))))))))))))) (d (n (b 1 (d (n (b 2 l (b 1 l (d (n (b 2 l (b 1 (d (n (b 1 l (d l)))) (d (n (b 1 l l))))))))))) (d (n (b 3 (b 1 (d (n (b 1 (d (n (b 2 (b 1 (d (n (b 1 l l))) (d (n (b 1 l (b 1 (d (n (b 3 l l))) l))))) (b 1 l (b 1 l l))))) (d (n (b 3 (b 1 (d (n (b 1 l (d (n (b 3 l l)))))) (b 1 l (d (n (b 1 l (b 1 l (d (n (b 3 l l))))))))) (b 2 (b 1 (d (n (b 1 l l))) l) (b 1 l (d (n (b 1 l l))))))))))) (b 1 l (d l))) (b 2 (b 1 (d (n (b 1 l (d (n (b 4 l l)))))) (d (n (b 2 (b 1 l l) (b 1 (d l) l))))) (b 1 (d (n (b 2 l (b 1 (d (n (b 2 l l))) (d (n (b 5 (b 2 l l) (b 3 l l)))))))) (d (n (b 3 (b 1 l (b 1 l l)) (b 2 (b 1 (d (n (b 3 l (b 2 l l)))) l) (b 1 (d (n l)) l)))))))))))))))))

end LangtonsAnt.RankPorts.Delay
