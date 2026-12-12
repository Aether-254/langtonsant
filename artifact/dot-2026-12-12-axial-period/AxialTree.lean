import AxialScan

/-! Kernel-checked exclusions. Each leaf checks all its continuations.
The numbers at internal nodes only split the interval of next jumps. -/
namespace LangtonsAnt.AxialScan
set_option maxHeartbeats 1000000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
set_option quotPrecheck false
local notation "l" => (by decide +kernel)
local notation "u " t:arg => single t
local notation "b " m:arg n:arg x:arg y:arg => splitRange m n x y
local notation "d " n:arg t:arg => descend n (by decide +kernel) t

theorem easy : verify 5 (root 3) = true :=
  (d 48
    (b 24 24
      (b 12 12
        (b 6 6
          (b 3 3
            (b 1 2
              (u
                (d 46
                  (b 23 23 (b 11 12 (b 5 6 (b 2 3 (b 1 1 (u (d 44 (b 22 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 l l) (b 1 2 l (b 1 1 l l))) (b 3 3 (b 1 2 l l) (b 1 2 l l))) (b 5 6 (b 2 3 l l) l)) l))) (u (d 44 (b 22 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 l l) (b 1 2 l (b 1 1 l l))) (b 3 3 (b 1 2 l (b 1 1 l l)) (b 1 2 l l))) (b 5 6 (b 2 3 l (b 1 2 l l)) (b 3 3 l l))) l)))) (b 1 2 (u (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 6 (b 2 3 l l) l)) l))) (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 l (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))))) (b 3 3 (b 1 2 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))))) (b 1 2 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l))))))) (b 6 6 (b 3 3 (b 1 2 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))) (b 1 2 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 l l) l)))))) (b 3 3 (b 1 2 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (b 1 1 l (u (d 26 (b 13 13 (b 6 7 l l) l))))) (b 1 2 l (b 1 1 (u (d 24 (b 12 12 l l))) l))))) l)))
              (b 1 1
                (u
                  (d 44 (b 22 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 (b 2 2 l l) l)) l))) (u (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l (b 1 1 l l))) (b 2 3 l (b 1 2 l l))) (b 5 6 (b 2 3 l l) (b 3 3 l l))) l)))) (b 1 2 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))))) (b 3 3 (b 1 2 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))))) (b 1 2 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))))) (b 5 6 (b 2 3 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))))) (b 3 3 (b 1 2 (u (d 26 (b 13 13 (b 6 7 l l) l))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) l)) (b 1 2 l l)))) l)))
                (u
                  (d 44 (b 22 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 (u (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 6 (b 2 3 l l) l)) l))) (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 l (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))) (b 1 2 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l)))))) (b 3 3 (b 1 2 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))))) (b 1 2 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l))) (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))))) (b 5 6 (b 2 3 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 4 l l)) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 l l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))))) (b 3 3 (b 1 2 l (b 1 1 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) l)) (b 1 2 (u (d 24 (b 12 12 (b 6 6 l l) l))) l)))) l)))))
            (b 1 2
              (u
                (d 44
                  (b 22 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 (u (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 l (b 1 2 l (b 1 1 l l))) (b 2 3 (b 1 1 l l) (b 1 2 l l))) (b 5 6 (b 2 3 l l) (b 3 3 l l))) l))) (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))) (b 1 2 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l (b 1 1 l l))) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l)))))) (b 3 3 (b 1 2 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))))) (b 1 2 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))))) (b 5 6 (b 2 3 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))))) (b 3 3 (b 1 2 (u (d 26 (b 13 13 (b 6 7 l l) l))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) l)) (b 1 2 l l)))) l)))
              (b 1 1
                (u
                  (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))) (b 1 2 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l))) (b 1 1 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l)))))) (b 2 3 (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l)))) (b 1 2 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 4 l l)) l))) (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 4 l l)) l))))))) (b 5 6 (b 2 3 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 28 (b 14 14 (b 7 7 l l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) l))) (b 3 3 (b 1 2 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) (b 1 1 l (u (d 24 (b 12 12 (b 6 6 l l) l))))) l))) (b 10 11 (b 5 5 (b 2 3 l l) l) l))))
                (u
                  (d 42 (b 21 21 (b 10 11 (b 5 5 (b 2 3 (b 1 1 (u (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 l l) (b 1 2 l l)) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 l l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l)))) (b 1 2 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l)))))) (b 2 3 (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l)))) (b 1 2 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))))) (b 5 6 (b 2 3 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l)))))) (b 3 3 (b 1 2 (u (d 26 (b 13 13 (b 6 7 l l) l))) (b 1 1 (u (d 24 (b 12 12 l l))) l)) (b 1 2 l l)))) l))))))
          (b 3 3
            (b 1 2
              (u
                (d 40
                  (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l l)) (b 5 5 (b 2 3 l l) l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l)))) (b 1 2 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l)))))) (b 2 3 (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l)))) (b 1 2 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) (b 4 4 l l)) l))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))))))) (b 5 5 (b 2 3 (b 1 1 (u (d 28 (b 14 14 (b 7 7 l l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 2 l (b 1 1 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) l))) (b 2 3 (b 1 1 (u (d 24 (b 12 12 (b 6 6 l l) l))) l) (b 1 2 (u (d 22 (b 11 11 (b 5 6 l l) l))) l)))) l)))
              (b 1 1
                (u
                  (d 40 (b 20 20 (b 10 10 (b 5 5 (b 2 3 (b 1 1 (u (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 l l) l) (b 2 3 l (b 1 2 l l))) (b 5 5 (b 2 3 l l) l)) l))) (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l)))) (b 1 2 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 4 l l)) l)))))) (b 2 3 (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 4 l l)) l)))) (b 1 2 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))))))) (b 5 5 (b 2 3 (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 2 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) (u (d 24 (b 12 12 (b 6 6 l l) l)))))) (b 2 3 (b 1 1 l l) (b 1 2 l l)))) l)))
                (u
                  (d 38 (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l)))) (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))))) (b 2 3 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l)))) (b 1 2 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 l l) l))))))) (b 5 5 (b 2 3 (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) l) (b 1 2 (u (d 24 (b 12 12 (b 6 6 l l) l))) (b 1 1 l (u (d 24 (b 12 12 (b 6 6 (b 3 3 l l) l) l)))))) (b 2 3 (b 1 1 l (u (d 22 (b 11 11 (b 5 6 l l) l)))) l))) (b 9 10 (b 4 5 l l) l))))))
            (b 1 2
              (u
                (d 38
                  (b 19 19 (b 9 10 (b 4 5 (b 2 2 (b 1 1 (u (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 l l) (b 2 3 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l)))) (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))))) (b 2 3 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) (b 4 4 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l)))) (b 1 2 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))))))) (b 5 5 (b 2 3 (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l)))) (b 1 2 (u (d 26 (b 13 13 (b 6 7 l l) l))) (b 1 1 (u (d 24 (b 12 12 (b 6 6 l l) l))) l))) (b 2 3 (b 1 1 (u (d 22 (b 11 11 l l))) l) (b 1 2 l l)))) l)))
              (b 1 1
                (u
                  (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l)))) (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))) (b 2 3 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 28 (b 14 14 (b 7 7 l l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) l)))) (b 4 5 (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) l) (b 1 1 (u (d 24 (b 12 12 (b 6 6 (b 3 3 l l) l) l))) l)) (b 2 3 l (b 1 2 l l)))) l)))
                (u
                  (d 36 (b 18 18 (b 9 9 (b 4 5 (b 2 2 (b 1 1 (u (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 l l) (b 2 2 l l)) (b 4 5 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l)))) (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) (b 4 4 l l)) l))) (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))))) (b 2 3 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 2 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 24 (b 12 12 (b 6 6 l l) l))))))) (b 4 5 (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) (u (d 24 (b 12 12 (b 6 6 (b 3 3 l l) l) l)))) (b 1 1 l (u (d 22 (b 11 11 (b 5 6 l l) l))))) (b 2 3 (b 1 1 l l) l))) l)))))))
        (b 6 6
          (b 3 3
            (b 1 2
              (u
                (d 34
                  (b 17 17 (b 8 9 (b 4 4 (b 2 2 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))))) (b 2 2 (b 1 1 (u (d 28 (b 14 14 (b 7 7 l l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 1 l (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l)))))) (b 4 5 (b 2 2 (b 1 1 l (u (d 24 (b 12 12 (b 6 6 l l) l)))) (b 1 1 l (u (d 22 (b 11 11 (b 5 6 l l) l))))) (b 2 3 l l))) (b 8 9 l l))))
              (b 1 1
                (u
                  (d 34 (b 17 17 (b 8 9 (b 4 4 (b 2 2 (b 1 1 (u (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 l l) l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l)))) (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))))) (b 2 2 (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) (u (d 26 (b 13 13 (b 6 7 l l) l)))))) (b 4 5 (b 2 2 (b 1 1 (u (d 24 (b 12 12 (b 6 6 (b 3 3 l l) l) l))) l) (b 1 1 l l)) (b 2 3 (b 1 1 l l) l))) l)))
                (u
                  (d 32 (b 16 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 l l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))))) (b 2 2 (b 1 1 l (u (d 26 (b 13 13 (b 6 7 l l) l)))) (b 1 1 l (u (d 24 (b 12 12 (b 6 6 l l) l)))))) (b 4 4 (b 2 2 (b 1 1 l (u (d 22 (b 11 11 l l)))) l) (b 2 2 l l))) l)))))
            (b 1 2
              (u
                (d 32
                  (b 16 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 (u (d 30 (b 15 15 (b 7 8 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l)))) (b 1 1 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))))) (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))) (u (d 26 (b 13 13 (b 6 7 l l) l)))) (b 1 1 (u (d 24 (b 12 12 (b 6 6 l l) l))) l))) (b 4 4 (b 2 2 (b 1 1 (u (d 22 (b 11 11 (b 5 6 l l) l))) l) (b 1 1 l l)) l)) l)))
              (b 1 1
                (u
                  (d 30 (b 15 15 (b 7 8 (b 3 4 (b 1 2 (u (d 28 (b 14 14 (b 7 7 l l) l))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) l)) (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) l) (b 1 1 (u (d 24 (b 12 12 l l))) l))) (b 4 4 (b 2 2 l l) l)) l)))
                (u
                  (d 30 (b 15 15 (b 7 8 (b 3 4 (b 1 2 (u (d 28 (b 14 14 (b 7 7 (b 3 4 l l) l) l))) (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) (u (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l))))) (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) (u (d 24 (b 12 12 (b 6 6 l l) l)))) (b 1 1 l (u (d 22 (b 11 11 (b 5 6 l l) l)))))) (b 4 4 (b 2 2 (b 1 1 l l) l) l)) l))))))
          (b 3 3
            (b 1 2
              (u
                (d 28
                  (b 14 14 (b 7 7 (b 3 4 (b 1 2 l (b 1 1 l l)) (b 2 2 l l)) (b 3 4 l l)) l)))
              (b 1 1
                (u
                  (d 28 (b 14 14 (b 7 7 (b 3 4 (b 1 2 (u (d 26 (b 13 13 (b 6 7 l l) l))) (b 1 1 l (u (d 24 (b 12 12 (b 6 6 l l) l))))) (b 2 2 (b 1 1 l l) (b 1 1 l l))) (b 3 4 l l)) l)))
                (u
                  (d 26 (b 13 13 (b 6 7 (b 3 3 l l) l) l)))))
            (b 1 2
              (u
                (d 26
                  (b 13 13 (b 6 7 (b 3 3 (b 1 2 (u (d 24 (b 12 12 l l))) (b 1 1 l l)) (b 1 2 l l)) (b 3 4 l l)) l)))
              (b 1 1 l
                (u
                  (d 24 (b 12 12 (b 6 6 (b 3 3 (b 1 2 l l) l) l) l)))))))) l))

theorem early : verify 6 (root 0) = true :=
  (d 12
    (b 6 6
      (b 3 3
        (b 1 2
          (u
            (d 10
              (b 5 5
                (b 2 3
                  (b 1 1 (u (d 8 (b 4 4 (b 2 2 l l) l))) (u (d 8 (b 4 4 (b 2 2 (b 1 1 (u (d 26 (b 13 13 (b 6 7 l l) l))) (u (d 16 (b 8 8 (b 4 4 l l) l)))) l) l))))
                  (b 1 2 l (b 1 1 (u (d 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 l l) (b 1 1 l l)) l) l))) l)))
                (b 2 3 l l))))
          (b 1 1
            (u
              (d 20
                (b 10 10
                  (b 5 5 (b 2 3 (b 1 1 (u (d 22 (b 11 11 (b 5 6 (b 2 3 (b 1 1 l (u (d 20 (b 10 10 (b 5 5 (b 2 3 l l) l) l)))) (b 1 2 (u (d 20 (b 10 10 l l))) (b 1 1 (u (d 18 (b 9 9 (b 4 5 l l) l))) l))) (b 3 3 (b 1 2 l (b 1 1 l l)) l)) l))) (u (d 18 (b 9 9 (b 4 5 (b 2 2 (b 1 1 (u (d 16 (b 8 8 l l))) l) (b 1 1 l l)) (b 2 3 l l)) l)))) (b 1 2 (u (d 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 l l) l) l) l))) (b 1 1 (u (d 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 l l) (b 1 1 (u (d 20 (b 10 10 (b 5 5 (b 2 3 l (b 1 2 l l)) l) l))) l)) l) l))) (u (d 14 (b 7 7 (b 3 4 l l) l)))))) (b 2 3 (b 1 1 (u (d 14 (b 7 7 (b 3 4 (b 1 2 l l) l) l))) l) (b 1 2 l l))) l)))
            (u
              (d 8
                (b 4 4
                  (b 2 2 (b 1 1 (u (d 6 (b 3 3 l l))) (u (d 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 (u (d 22 (b 11 11 (b 5 6 l l) l))) l) l) l) l)))) (b 1 1 l l))
                  (b 2 2 (b 1 1 l (u (d 12 (b 6 6 (b 3 3 (b 1 2 l l) l) l)))) l))))))
        (b 1 2
          (u
            (d 8
              (b 4 4
                (b 2 2
                  (b 1 1 (u (d 6 (b 3 3 (b 1 2 (u (d 24 (b 12 12 (b 6 6 l l) l))) l) l))) (u (d 16 (b 8 8 (b 4 4 (b 2 2 (b 1 1 l l) (b 1 1 l l)) l) l)))) l) l)))
          (b 1 1
            (u
              (d 6
                (b 3 3
                  (b 1 2 l (b 1 1 (u (d 14 (b 7 7 (b 3 4 (b 1 2 l l) l) l))) l)) l)))
            (u
              (d 6
                (b 3 3
                  (b 1 2 l (b 1 1 (u (d 14 (b 7 7 (b 3 4 (b 1 2 l l) l) l))) (u (d 12 (b 6 6 (b 3 3 (b 1 2 (u (d 18 (b 9 9 (b 4 5 (b 2 2 l l) l) l))) l) l) l))))) l))))))
      (b 3 3
        (b 1 2 l
          (b 1 1 l l)) l)))

end LangtonsAnt.AxialScan

