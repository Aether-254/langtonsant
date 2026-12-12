import RankedBand

/-! Mechanical partition of the conjunction only. The kernel checks
each leaf directly and internal nodes cover both halves. -/
namespace LangtonsAnt.RankPorts.Band
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8192
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "b " k:arg x:arg y:arg => divide k x y
local notation "d " t:arg => descend (by decide +kernel) t
local notation "n " t:arg => node t

theorem bandCheapTop :
    (Query.mk true true).verify 7 start = true :=
  (n (b 1 (d (n (b 8 (b 4 (b 2 (b 1 l (d (n (b 38 (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 (b 2 l l) (b 2 l l)))))))) (b 1 (d (n (b 38 (b 19 (b 9 (b 4 l (b 2 l l)) (b 5 l l)) (b 9 (b 4 l l) (b 5 l l))) (b 19 (b 9 (b 4 l l) (b 5 l l)) (b 10 (b 5 l l) (b 5 l (b 2 l (b 1 l l)))))))) l)) (b 2 (b 1 l (d (n (b 5 l (b 2 l (b 1 l (b 1 l l))))))) (b 1 (d (n (b 4 l l))) l))) (b 4 (b 2 (b 1 l (d (n (b 4 l l)))) (b 1 (d (n (b 5 l (b 2 l (b 1 l (b 1 l l)))))) l)) (b 2 l l))))) (b 1 (d (n (b 2 (b 1 (d (n (b 5 (b 2 (b 1 l (d (n (b 12 (b 6 l l) (b 6 l l))))) (b 1 l (b 1 (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) l))) (b 2 (b 1 (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) l) (b 1 (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) (b 1 (d (n (b 2 l (b 1 l (d (n (b 8 (b 4 l l) l))))))) (d (n (b 2 (b 1 (d (n (b 32 (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 (b 4 l l) l)) (b 16 (b 8 l (b 4 l l)) (b 8 (b 4 l l) l))))) (d (n (b 29 (b 14 (b 7 l l) (b 7 l l)) (b 14 (b 7 (b 3 l l) l) (b 7 l l)))))) (b 1 (d (n (b 4 l l))) (d (n (b 10 (b 5 l l) (b 5 l l)))))))))))))) l) (b 1 (d (n (b 1 (d (n (b 12 (b 6 l l) (b 6 l l)))) (d (n (b 12 (b 6 l l) l)))))) l)))) (d (n (b 2 (b 1 (d (n (b 5 (b 2 (b 1 l (d (n (b 12 (b 6 l l) (b 6 l l))))) (b 1 l (b 1 (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) (d (n (b 2 (b 1 l l) (b 1 l (d (n (b 8 (b 4 l l) l)))))))))) (b 2 (b 1 l (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l))))) (b 1 l (b 1 (d (n (b 12 (b 6 (b 3 l l) l) (b 6 l l)))) (d (n (b 2 (b 1 (d (n (b 32 (b 16 (b 8 (b 4 l l) l) (b 8 (b 4 l l) (b 4 l l))) (b 16 (b 8 (b 4 l l) (b 4 l l)) (b 8 l l))))) (d (n (b 4 l l)))) (b 1 (d (n (b 29 (b 14 (b 7 (b 3 l l) l) (b 7 l l)) (b 14 (b 7 l l) (b 7 l l))))) (d (n (b 10 (b 5 l l) (b 5 l l)))))))))))))) (d (n (b 1 (d (n (b 12 (b 6 l l) (b 6 l l)))) (d (n (b 12 (b 6 l l) (b 6 l l)))))))) l))))))

end LangtonsAnt.RankPorts.Band
