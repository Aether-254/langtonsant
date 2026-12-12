import RecordGate

/-! A partition of the unknown initial board. `fork` proves both
color choices; `leaf` discharges its entire subtree by kernel reduction.
The partition has no semantic role in the speed argument. -/
namespace LangtonsAnt.RecordFront.Gated
set_option maxHeartbeats 1000000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 8192
set_option quotPrecheck false

local notation "leaf" => valid_of_check (fuel := 144) (by decide) (by decide +kernel)
local notation "fork " p:arg x:arg y:arg => valid_split p (by unfold Box; decide) x y

theorem thirtyFive : Valid 35 4 (2^3935) 0 :=
  (fork (-1, 0)
    (fork (-1, -1)
      (fork (-2, -1)
        (fork (-2, 0) leaf
          (fork (-3, 0)
            (fork (-3, 1)
              (fork (-2, 1)
                (fork (-3, -1)
                  (fork (-4, -1)
                    (fork (-4, 0) leaf
                      (fork (-5, 0)
                        (fork (-5, 1)
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-5, 2)
                                  (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf) leaf) leaf)) leaf) leaf)) leaf) leaf)
                (fork (-3, 2)
                  (fork (-4, 3)
                    (fork (-4, 2)
                      (fork (-5, 2)
                        (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                        (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)) leaf)
                    (fork (-4, 2)
                      (fork (-5, 2)
                        (fork (-5, 3) leaf
                          (fork (-6, 3)
                            (fork (-6, 4) leaf
                              (fork (-7, 4)
                                (fork (-7, 5) leaf (fork (-8, 5) leaf leaf))
                                (fork (-7, 3) (fork (-8, 3) leaf leaf) leaf)))
                            (fork (-6, 2)
                              (fork (-7, 2)
                                (fork (-7, 3) leaf (fork (-8, 3) leaf leaf))
                                (fork (-7, 1) (fork (-8, 1) leaf leaf) leaf)) leaf)))
                        (fork (-5, 1)
                          (fork (-6, 1)
                            (fork (-6, 2) leaf
                              (fork (-7, 2)
                                (fork (-7, 3) leaf (fork (-8, 3) leaf leaf)) (fork (-7, 1) leaf leaf)))
                            (fork (-6, 0)
                              (fork (-7, 0)
                                (fork (-7, 1) leaf
                                  (fork (-8, 1) (fork (-8, 2) leaf leaf) leaf))
                                (fork (-7, -1) leaf leaf))
                              (fork (-5, 0)
                                (fork (-5, -1) leaf leaf) leaf)))
                          (fork (-4, 1)
                            (fork (-4, 0)
                              (fork (-5, 0) leaf
                                (fork (-5, -1) leaf leaf)) leaf)
                            (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))))) leaf))
                  (fork (-4, 3) leaf
                    (fork (-4, 2) (fork (-5, 2) leaf leaf) leaf))))
              (fork (-4, 1) (fork (-4, 2) leaf leaf)
                (fork (-4, 0) (fork (-5, 0) leaf leaf)
                  (fork (-2, 1) leaf
                    (fork (-3, 2)
                      (fork (-4, 3) leaf
                        (fork (-4, 2)
                          (fork (-5, 2)
                            (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                            (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)) leaf)) leaf)))))
            (fork (-3, -1)
              (fork (-4, -1)
                (fork (-4, 0) leaf
                  (fork (-5, 0)
                    (fork (-5, 1)
                      (fork (-4, 1) leaf
                        (fork (-4, 2)
                          (fork (-3, 2)
                            (fork (-3, 1) leaf
                              (fork (-2, 1) leaf
                                (fork (-5, 2)
                                  (fork (-5, 3) leaf
                                    (fork (-6, 3)
                                      (fork (-6, 4) leaf
                                        (fork (-7, 4)
                                          (fork (-7, 5) leaf (fork (-8, 5) leaf leaf))
                                          (fork (-7, 3) (fork (-8, 3) leaf leaf) leaf)))
                                      (fork (-6, 2)
                                        (fork (-7, 2)
                                          (fork (-7, 3) leaf (fork (-8, 3) leaf leaf)) (fork (-7, 1) leaf leaf)) leaf))) leaf))) leaf) leaf))
                      (fork (-6, 1) leaf
                        (fork (-6, 0) leaf
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-3, 1) leaf
                                  (fork (-2, 1) leaf
                                    (fork (-5, 2)
                                      (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf))))) leaf))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1)
                        (fork (-6, 0)
                          (fork (-5, 0) leaf
                            (fork (-5, 1)
                              (fork (-4, 1) leaf
                                (fork (-4, 2)
                                  (fork (-3, 2)
                                    (fork (-3, 1) leaf
                                      (fork (-2, 1) leaf
                                        (fork (-5, 2)
                                          (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf)) leaf) leaf)) leaf)
                  (fork (-3, -2) leaf
                    (fork (-4, 0) leaf
                      (fork (-5, 0)
                        (fork (-5, 1)
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-3, 1) leaf
                                  (fork (-2, 1) leaf
                                    (fork (-5, 2)
                                      (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf) leaf))))) leaf)))
        (fork (-2, -2)
          (fork (-3, -2)
            (fork (-3, -1) leaf
              (fork (-4, -1)
                (fork (-4, 0)
                  (fork (-3, 0) leaf
                    (fork (-3, 1)
                      (fork (-2, 1) leaf
                        (fork (-3, 2)
                          (fork (-4, 3) leaf
                            (fork (-4, 2)
                              (fork (-5, 2)
                                (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                                (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)) leaf)) leaf)) leaf))
                  (fork (-5, 0)
                    (fork (-5, 1)
                      (fork (-4, 1) leaf
                        (fork (-4, 2)
                          (fork (-3, 2)
                            (fork (-3, 1) leaf
                              (fork (-2, 1) leaf
                                (fork (-5, 2)
                                  (fork (-5, 3) leaf
                                    (fork (-6, 3)
                                      (fork (-6, 4) leaf
                                        (fork (-7, 4)
                                          (fork (-7, 5) leaf (fork (-8, 5) leaf leaf))
                                          (fork (-7, 3) (fork (-8, 3) leaf leaf) leaf)))
                                      (fork (-6, 2)
                                        (fork (-7, 2)
                                          (fork (-7, 3) leaf (fork (-8, 3) leaf leaf)) (fork (-7, 1) leaf leaf)) leaf))) leaf))) leaf) leaf))
                      (fork (-6, 1) leaf
                        (fork (-6, 0) leaf
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-3, 1) leaf
                                  (fork (-2, 1) leaf
                                    (fork (-5, 2)
                                      (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)))))
                    (fork (-5, -1) leaf leaf)))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1)
                        (fork (-6, 0)
                          (fork (-5, 0) leaf
                            (fork (-5, 1)
                              (fork (-4, 1) leaf
                                (fork (-4, 2)
                                  (fork (-3, 2)
                                    (fork (-3, 1) leaf
                                      (fork (-2, 1) leaf
                                        (fork (-5, 2)
                                          (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf)) leaf) leaf)) leaf) leaf)))
            (fork (-3, -3)
              (fork (-4, -3)
                (fork (-4, -2) leaf
                  (fork (-5, -2)
                    (fork (-5, -1)
                      (fork (-4, -1) leaf
                        (fork (-4, 0) leaf
                          (fork (-5, 0)
                            (fork (-5, 1)
                              (fork (-4, 1) leaf
                                (fork (-4, 2)
                                  (fork (-3, 2)
                                    (fork (-3, 1) leaf
                                      (fork (-2, 1) leaf
                                        (fork (-5, 2)
                                          (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf) leaf)))
                      (fork (-6, -1)
                        (fork (-6, 0)
                          (fork (-5, 0) leaf
                            (fork (-5, 1)
                              (fork (-4, 1) leaf
                                (fork (-4, 2)
                                  (fork (-3, 2)
                                    (fork (-3, 1) leaf
                                      (fork (-2, 1) leaf
                                        (fork (-5, 2)
                                          (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf)) leaf) leaf)) leaf)) leaf)
              (fork (-2, -3)
                (fork (-2, -4) leaf
                  (fork (-1, -4)
                    (fork (-1, -5) leaf leaf) leaf))
                (fork (-3, -1) leaf
                  (fork (-4, -1)
                    (fork (-4, 0) leaf
                      (fork (-5, 0)
                        (fork (-5, 1)
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-3, 1) leaf
                                  (fork (-2, 1) leaf
                                    (fork (-5, 2)
                                      (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf) leaf)) leaf)))))
          (fork (-1, -2)
            (fork (-1, -3)
              (fork (-2, -3)
                (fork (-2, 0) leaf (fork (-3, 0) leaf leaf))
                (fork (-2, -4) leaf leaf))
              (fork (0, -3)
                (fork (0, -4) leaf
                  (fork (1, -4) leaf
                    (fork (1, -3)
                      (fork (2, -3) leaf
                        (fork (1, -2) leaf
                          (fork (0, -2)
                            (fork (-2, -3) leaf
                              (fork (-2, -4) leaf leaf)) leaf))) leaf))) leaf))
            (fork (-2, 0) leaf
              (fork (-3, 0)
                (fork (-3, 1)
                  (fork (-2, 1) leaf
                    (fork (-3, 2)
                      (fork (-4, 3) leaf
                        (fork (-4, 2)
                          (fork (-5, 2)
                            (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                            (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)) leaf)) leaf)) (fork (-4, 1) leaf leaf))
                (fork (-3, -1)
                  (fork (-4, -1)
                    (fork (-4, 0) leaf
                      (fork (-5, 0)
                        (fork (-5, 1)
                          (fork (-4, 1) leaf
                            (fork (-4, 2)
                              (fork (-3, 2)
                                (fork (-3, 1) leaf
                                  (fork (-2, 1) leaf
                                    (fork (-5, 2)
                                      (fork (-5, 3) leaf (fork (-6, 3) leaf leaf)) leaf))) leaf) leaf)) leaf) leaf)) leaf) leaf))))))
      (fork (-2, 1)
        (fork (-2, 0)
          (fork (-3, 0) leaf
            (fork (-3, -1) leaf
              (fork (-2, -1)
                (fork (-2, -2) leaf
                  (fork (-1, -2)
                    (fork (-1, -3) leaf
                      (fork (0, -3) leaf
                        (fork (0, -2)
                          (fork (1, -2) leaf
                            (fork (-3, -2) leaf
                              (fork (-3, -3)
                                (fork (-4, -3)
                                  (fork (-4, -2)
                                    (fork (-2, -3)
                                      (fork (-2, -4) leaf
                                        (fork (-1, -4) leaf leaf)) leaf)
                                    (fork (-5, -2)
                                      (fork (-5, -1)
                                        (fork (-4, -1) leaf (fork (-4, 0) leaf leaf))
                                        (fork (-6, -1)
                                          (fork (-6, 0) leaf
                                            (fork (-7, 0) (fork (-7, 1) leaf leaf) leaf)) leaf))
                                      (fork (-5, -3)
                                        (fork (-6, -3)
                                          (fork (-6, -2) leaf
                                            (fork (-7, -2) leaf leaf)) leaf) leaf)))
                                  (fork (-4, -4)
                                    (fork (-5, -4)
                                      (fork (-5, -3) leaf
                                        (fork (-6, -3)
                                          (fork (-6, -2) leaf
                                            (fork (-7, -2) leaf leaf)) leaf))
                                      (fork (-5, -5) leaf
                                        (fork (-4, -5)
                                          (fork (-4, -6) leaf
                                            (fork (-3, -6) leaf leaf)) leaf)))
                                    (fork (-3, -4)
                                      (fork (-3, -5) leaf
                                        (fork (-2, -5)
                                          (fork (-2, -6) leaf
                                            (fork (-1, -6) leaf leaf)) leaf))
                                      (fork (-4, -2) leaf
                                        (fork (-5, -2) leaf leaf)))))
                                (fork (-2, -3)
                                  (fork (-2, -4)
                                    (fork (-3, -4) leaf
                                      (fork (-3, -5)
                                        (fork (-4, -5) leaf leaf)
                                        (fork (-2, -5)
                                          (fork (-2, -6) leaf
                                            (fork (-1, -6) leaf leaf)) leaf)))
                                    (fork (-1, -4)
                                      (fork (-1, -5)
                                        (fork (-2, -5) leaf
                                          (fork (-2, -6) leaf leaf))
                                        (fork (0, -5)
                                          (fork (0, -6) leaf
                                            (fork (1, -6) (fork (1, -7) leaf leaf) leaf)) leaf))
                                      (fork (0, -4) leaf (fork (1, -4) leaf leaf)))) leaf)))) leaf))) leaf)) leaf))) leaf)
        (fork (-2, 0)
          (fork (-3, 0) leaf
            (fork (-3, -1) leaf
              (fork (-2, -1) leaf leaf)))
          (fork (-3, 2) leaf
            (fork (-3, 1)
              (fork (-4, 1)
                (fork (-4, 2)
                  (fork (-3, 0) leaf
                    (fork (-3, -1) leaf
                      (fork (-2, -1)
                        (fork (-2, -2) leaf
                          (fork (-1, -2)
                            (fork (-1, -3) leaf
                              (fork (0, -3) leaf
                                (fork (0, -2)
                                  (fork (1, -2) leaf
                                    (fork (-3, -2) leaf
                                      (fork (-3, -3)
                                        (fork (-4, -3)
                                          (fork (-4, -2) leaf leaf)
                                          (fork (-4, -4) leaf leaf))
                                        (fork (-2, -3)
                                          (fork (-2, -4) leaf
                                            (fork (-1, -4) leaf leaf)) leaf)))) leaf))) leaf)) leaf)))
                  (fork (-5, 2)
                    (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                    (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)))
                (fork (-4, 0)
                  (fork (-5, 0)
                    (fork (-5, 1) leaf (fork (-6, 1) leaf leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf)
                      (fork (-4, -1)
                        (fork (-4, -2) leaf
                          (fork (-3, -2) leaf leaf)) leaf)))
                  (fork (-3, 0)
                    (fork (-3, -1)
                      (fork (-4, -1) leaf
                        (fork (-4, -2) leaf leaf))
                      (fork (-2, -1)
                        (fork (-2, -2) leaf
                          (fork (-1, -2)
                            (fork (-1, -3) leaf
                              (fork (0, -3) leaf
                                (fork (0, -2)
                                  (fork (1, -2) leaf
                                    (fork (-4, 3) leaf
                                      (fork (-4, 2) (fork (-5, 2) leaf leaf) leaf))) leaf))) leaf)) leaf)) leaf)))
              (fork (-3, 0) leaf
                (fork (-3, -1)
                  (fork (-4, -1)
                    (fork (-4, 0)
                      (fork (-2, -1)
                        (fork (-2, -2) leaf
                          (fork (-1, -2)
                            (fork (-1, -3) leaf
                              (fork (0, -3) leaf
                                (fork (0, -2)
                                  (fork (1, -2) leaf
                                    (fork (-3, -2) leaf
                                      (fork (-3, -3)
                                        (fork (-4, -3)
                                          (fork (-4, -2) leaf leaf)
                                          (fork (-4, -4) leaf leaf))
                                        (fork (-2, -3)
                                          (fork (-2, -4) leaf
                                            (fork (-1, -4) leaf leaf)) leaf)))) leaf))) leaf)) leaf) leaf)
                    (fork (-4, -2) leaf
                      (fork (-3, -2)
                        (fork (-3, -3) leaf
                          (fork (-2, -3)
                            (fork (-2, -4) leaf
                              (fork (-1, -4) leaf
                                (fork (-1, -3)
                                  (fork (0, -3) leaf
                                    (fork (0, -2)
                                      (fork (1, -2) leaf
                                        (fork (-2, -1) leaf
                                          (fork (-2, -2) leaf
                                            (fork (-1, -2)
                                              (fork (0, -4) leaf (fork (1, -4) leaf leaf)) leaf)))) leaf)) leaf))) leaf)) leaf)))
                  (fork (-2, -1)
                    (fork (-2, -2)
                      (fork (-3, -2) leaf
                        (fork (-3, -3) leaf
                          (fork (-2, -3)
                            (fork (-2, -4) leaf
                              (fork (-1, -4) leaf
                                (fork (-1, -3)
                                  (fork (0, -3) leaf
                                    (fork (0, -2)
                                      (fork (1, -2) leaf
                                        (fork (-1, -2)
                                          (fork (0, -4) leaf (fork (1, -4) leaf leaf)) leaf)) leaf)) leaf))) leaf)))
                      (fork (-1, -2)
                        (fork (-1, -3) leaf
                          (fork (0, -3)
                            (fork (0, -4)
                              (fork (-1, -4)
                                (fork (0, -2)
                                  (fork (1, -2) leaf
                                    (fork (-3, -2) leaf
                                      (fork (-3, -3)
                                        (fork (-4, -3) leaf leaf) leaf))) leaf) leaf) leaf)
                            (fork (0, -2)
                              (fork (1, -2) leaf
                                (fork (-3, -2) leaf
                                  (fork (-3, -3)
                                    (fork (-4, -3)
                                      (fork (-4, -2)
                                        (fork (-2, -3)
                                          (fork (-2, -4) leaf
                                            (fork (-1, -4) leaf leaf)) leaf)
                                        (fork (-5, -2)
                                          (fork (-5, -1)
                                            (fork (-4, -1) leaf leaf)
                                            (fork (-6, -1)
                                              (fork (-6, 0) leaf
                                                (fork (-7, 0) (fork (-7, 1) leaf leaf) leaf)) leaf))
                                          (fork (-5, -3)
                                            (fork (-6, -3)
                                              (fork (-6, -2) leaf leaf) leaf) leaf)))
                                      (fork (-4, -4)
                                        (fork (-5, -4)
                                          (fork (-5, -3) leaf
                                            (fork (-6, -3)
                                              (fork (-6, -2) leaf
                                                (fork (-7, -2) leaf leaf)) leaf))
                                          (fork (-5, -5) leaf
                                            (fork (-4, -5)
                                              (fork (-4, -6) leaf
                                                (fork (-3, -6) leaf leaf)) leaf)))
                                        (fork (-3, -4)
                                          (fork (-3, -5) leaf
                                            (fork (-2, -5)
                                              (fork (-2, -6) leaf
                                                (fork (-1, -6) leaf leaf)) leaf)) leaf)))
                                    (fork (-2, -3)
                                      (fork (-2, -4)
                                        (fork (-3, -4) leaf
                                          (fork (-3, -5)
                                            (fork (-4, -5) leaf leaf)
                                            (fork (-2, -5)
                                              (fork (-2, -6) leaf
                                                (fork (-1, -6) leaf leaf)) leaf)))
                                        (fork (-1, -4)
                                          (fork (-1, -5)
                                            (fork (-2, -5) leaf
                                              (fork (-2, -6) leaf leaf))
                                            (fork (0, -5)
                                              (fork (0, -6) leaf
                                                (fork (1, -6) (fork (1, -7) leaf leaf) leaf)) leaf))
                                          (fork (0, -4) leaf (fork (1, -4) leaf leaf)))) leaf)))) leaf))) leaf)) leaf))))))))
    (fork (-1, -1)
      (fork (-2, -1)
        (fork (-2, 0)
          (fork (-2, 1) leaf
            (fork (-3, 0)
              (fork (-3, 1) leaf (fork (-4, 1) leaf leaf))
              (fork (-3, -1)
                (fork (-4, -1) leaf leaf) leaf)))
          (fork (-3, 0)
            (fork (-3, 1)
              (fork (-2, 1)
                (fork (-3, -1)
                  (fork (-4, -1) leaf leaf) leaf)
                (fork (-3, 2) leaf
                  (fork (-4, 3) leaf
                    (fork (-4, 2)
                      (fork (-5, 2)
                        (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                        (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)) leaf))))
              (fork (-4, 1)
                (fork (-4, 2)
                  (fork (-3, 2) leaf
                    (fork (-4, 3) leaf
                      (fork (-5, 4) leaf
                        (fork (-5, 3) (fork (-6, 3) leaf leaf) leaf))))
                  (fork (-5, 2)
                    (fork (-5, 3) leaf
                      (fork (-6, 3) (fork (-6, 4) leaf leaf) leaf))
                    (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)))
                (fork (-4, 0)
                  (fork (-5, 0)
                    (fork (-5, 1) leaf
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf) leaf)) leaf)))
            (fork (-3, -1)
              (fork (-4, -1)
                (fork (-4, 0) leaf
                  (fork (-5, 0)
                    (fork (-5, 1) (fork (-4, 1) leaf leaf)
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf) leaf)))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1) (fork (-6, 0) leaf leaf) leaf))
                    (fork (-5, -3) leaf leaf))
                  (fork (-3, -2)
                    (fork (-3, -3) leaf
                      (fork (-2, -3)
                        (fork (-2, -4) leaf leaf) leaf)) leaf))) leaf)))
        (fork (-2, -2)
          (fork (-3, -2)
            (fork (-3, -1)
              (fork (-1, -2)
                (fork (-1, -3) leaf
                  (fork (0, -3) (fork (0, -4) leaf leaf) leaf)) leaf)
              (fork (-4, -1)
                (fork (-4, 0)
                  (fork (-3, 0) leaf
                    (fork (-3, 1) leaf
                      (fork (-4, 1) (fork (-4, 2) leaf leaf) leaf)))
                  (fork (-5, 0)
                    (fork (-5, 1) (fork (-4, 1) leaf leaf)
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf) leaf)))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1) (fork (-6, 0) leaf leaf) leaf))
                    (fork (-5, -3) leaf leaf)) leaf)))
            (fork (-3, -3)
              (fork (-4, -3)
                (fork (-4, -2)
                  (fork (-2, -3) leaf leaf)
                  (fork (-5, -2)
                    (fork (-5, -1)
                      (fork (-4, -1) leaf (fork (-4, 0) leaf leaf))
                      (fork (-6, -1) (fork (-6, 0) leaf leaf) leaf)) leaf))
                (fork (-4, -4)
                  (fork (-5, -4)
                    (fork (-5, -3) leaf
                      (fork (-6, -3)
                        (fork (-6, -2) leaf leaf) leaf)) leaf)
                  (fork (-3, -4)
                    (fork (-3, -5) leaf
                      (fork (-2, -5)
                        (fork (-2, -6) leaf leaf) leaf)) leaf)))
              (fork (-2, -3)
                (fork (-2, -4)
                  (fork (-3, -4) leaf
                    (fork (-3, -5) leaf leaf))
                  (fork (-1, -4)
                    (fork (-1, -5) leaf
                      (fork (0, -5) (fork (0, -6) leaf leaf) leaf))
                    (fork (-1, -3) (fork (0, -3) leaf leaf) leaf)))
                (fork (-3, -1) leaf
                  (fork (-4, -1) (fork (-4, 0) leaf leaf) leaf)))))
          (fork (-1, -2)
            (fork (-1, -3)
              (fork (-2, -3) leaf
                (fork (-2, -4)
                  (fork (-3, -4)
                    (fork (-3, -3) leaf
                      (fork (-4, -3)
                        (fork (-4, -2) leaf leaf) leaf))
                    (fork (-3, -5) leaf
                      (fork (-2, -5) leaf leaf)))
                  (fork (-1, -4)
                    (fork (-1, -5) leaf
                      (fork (0, -5) (fork (0, -6) leaf leaf) leaf)) leaf)))
              (fork (0, -3)
                (fork (0, -4)
                  (fork (-1, -4) leaf
                    (fork (-1, -5) leaf
                      (fork (0, -5) (fork (0, -6) leaf leaf) leaf)))
                  (fork (1, -4)
                    (fork (1, -5) leaf
                      (fork (2, -5) (fork (2, -6) leaf leaf) leaf)) leaf))
                (fork (0, -2) (fork (1, -2) leaf leaf)
                  (fork (-2, -3) leaf leaf))))
            (fork (-2, 0) leaf
              (fork (-3, 0)
                (fork (-3, 1) leaf
                  (fork (-4, 1) (fork (-4, 2) leaf leaf) leaf))
                (fork (-3, -1)
                  (fork (-4, -1) leaf leaf) leaf))))))
      (fork (-2, 1)
        (fork (-2, 0)
          (fork (-3, 0)
            (fork (-3, 1)
              (fork (-2, -1) leaf leaf)
              (fork (-4, 1)
                (fork (-4, 2)
                  (fork (-3, 2) leaf
                    (fork (1, -2) leaf
                      (fork (1, -3)
                        (fork (0, -3) leaf
                          (fork (0, -4)
                            (fork (-1, -4) leaf leaf) leaf))
                        (fork (2, -3) (fork (2, -4) leaf leaf) leaf))))
                  (fork (-5, 2)
                    (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                    (fork (-5, 1) (fork (-6, 1) leaf leaf) (fork (-3, 2) leaf leaf))))
                (fork (-4, 0)
                  (fork (-5, 0)
                    (fork (-5, 1) leaf
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf) leaf)) leaf)))
            (fork (-3, -1)
              (fork (-4, -1)
                (fork (-4, 0) leaf
                  (fork (-5, 0)
                    (fork (-5, 1)
                      (fork (-4, 1) leaf
                        (fork (-4, 2) (fork (-3, 2) leaf leaf) leaf))
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1)
                      (fork (-6, -1) leaf leaf) leaf)))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1) (fork (-6, 0) leaf leaf) leaf))
                    (fork (-5, -3) leaf leaf))
                  (fork (-3, -2)
                    (fork (-3, -3) leaf
                      (fork (-2, -3) leaf leaf)) leaf)))
              (fork (-2, -1)
                (fork (-2, -2)
                  (fork (-3, -2) leaf
                    (fork (-3, -3)
                      (fork (-4, -3) leaf leaf) leaf))
                  (fork (-1, -2)
                    (fork (-1, -3) leaf (fork (0, -3) leaf leaf)) leaf))
                (fork (-3, 1) leaf
                  (fork (-4, 1)
                    (fork (-4, 2) (fork (-3, 2) leaf leaf) leaf) leaf)))))
          (fork (-2, -1) leaf
            (fork (-2, -2)
              (fork (-3, -2)
                (fork (-3, -1) leaf
                  (fork (-4, -1) leaf leaf))
                (fork (-3, -3)
                  (fork (-4, -3) leaf leaf)
                  (fork (-2, -3) leaf leaf)))
              (fork (-1, -2)
                (fork (-1, -3) leaf (fork (0, -3) leaf leaf)) leaf))))
        (fork (-2, 0)
          (fork (-3, 0)
            (fork (-3, 1)
              (fork (-2, -1) leaf
                (fork (-2, -2) leaf
                  (fork (-1, -2)
                    (fork (-1, -3) leaf
                      (fork (0, -3)
                        (fork (0, -4) leaf
                          (fork (1, -4) leaf
                            (fork (1, -3)
                              (fork (2, -3) leaf
                                (fork (1, -2) leaf
                                  (fork (0, -2)
                                    (fork (-2, -3) leaf
                                      (fork (-2, -4) leaf leaf)) leaf))) leaf))) leaf)) leaf)))
              (fork (-4, 1)
                (fork (-4, 2)
                  (fork (-3, 2) leaf
                    (fork (-4, 3) leaf
                      (fork (-5, 4) leaf
                        (fork (-5, 3)
                          (fork (-6, 3)
                            (fork (-6, 4) leaf (fork (-7, 4) leaf leaf))
                            (fork (-6, 2) (fork (-7, 2) leaf leaf) leaf)) leaf))))
                  (fork (-5, 2)
                    (fork (-5, 3) leaf (fork (-6, 3) leaf leaf))
                    (fork (-5, 1) (fork (-6, 1) leaf leaf) leaf)))
                (fork (-4, 0)
                  (fork (-5, 0)
                    (fork (-5, 1) leaf
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1) leaf leaf)) leaf)))
            (fork (-3, -1)
              (fork (-4, -1)
                (fork (-4, 0)
                  (fork (-2, -1) leaf leaf)
                  (fork (-5, 0)
                    (fork (-5, 1)
                      (fork (-4, 1) leaf (fork (-4, 2) leaf leaf))
                      (fork (-6, 1) (fork (-6, 2) leaf leaf) leaf))
                    (fork (-5, -1) leaf leaf)))
                (fork (-4, -2)
                  (fork (-5, -2)
                    (fork (-5, -1) leaf
                      (fork (-6, -1) (fork (-6, 0) leaf leaf) leaf))
                    (fork (-5, -3) leaf leaf))
                  (fork (-3, -2)
                    (fork (-3, -3) leaf
                      (fork (-2, -3)
                        (fork (-2, -4) leaf
                          (fork (-1, -4) leaf leaf)) leaf)) leaf)))
              (fork (-2, -1)
                (fork (-2, -2)
                  (fork (-3, -2) leaf
                    (fork (-3, -3)
                      (fork (-4, -3) leaf leaf)
                      (fork (-2, -3)
                        (fork (-2, -4) leaf
                          (fork (-1, -4) leaf leaf)) leaf)))
                  (fork (-1, -2)
                    (fork (-1, -3) leaf
                      (fork (0, -3)
                        (fork (0, -4) leaf (fork (1, -4) leaf leaf)) leaf))
                    (fork (0, -2) leaf (fork (1, -2) leaf leaf))))
                (fork (-3, 1) leaf
                  (fork (-4, 1) (fork (-4, 2) leaf leaf) leaf)))))
          (fork (-2, -1) leaf
            (fork (-2, -2)
              (fork (-3, -2)
                (fork (-3, -1)
                  (fork (-1, -2)
                    (fork (-1, -3) leaf
                      (fork (0, -3)
                        (fork (0, -4) leaf
                          (fork (1, -4) leaf
                            (fork (1, -3)
                              (fork (2, -3) leaf
                                (fork (1, -2) leaf
                                  (fork (0, -2)
                                    (fork (-2, -3) leaf
                                      (fork (-2, -4) leaf leaf)) leaf))) leaf))) leaf)) leaf)
                  (fork (-4, -1) (fork (-4, 0) leaf leaf) leaf))
                (fork (-3, -3)
                  (fork (-4, -3) leaf leaf)
                  (fork (-2, -3)
                    (fork (-2, -4) leaf
                      (fork (-1, -4)
                        (fork (-1, -5) leaf
                          (fork (0, -5) leaf
                            (fork (0, -4)
                              (fork (1, -4) leaf
                                (fork (1, -3)
                                  (fork (2, -3) leaf
                                    (fork (1, -2) leaf (fork (0, -2) leaf leaf))) leaf)) leaf))) leaf)) leaf)))
              (fork (-1, -2)
                (fork (-1, -3)
                  (fork (-2, -3) leaf
                    (fork (-2, -4) leaf
                      (fork (-1, -4)
                        (fork (-1, -5) leaf
                          (fork (0, -5) leaf
                            (fork (0, -4)
                              (fork (1, -4) leaf
                                (fork (1, -3)
                                  (fork (2, -3) leaf
                                    (fork (1, -2) leaf (fork (0, -2) leaf leaf))) leaf)) leaf))) leaf)))
                  (fork (0, -3)
                    (fork (0, -4) leaf
                      (fork (1, -4)
                        (fork (1, -5)
                          (fork (0, -5)
                            (fork (1, -3)
                              (fork (2, -3) leaf
                                (fork (1, -2) leaf (fork (0, -2) leaf leaf))) leaf) leaf) leaf)
                        (fork (1, -3)
                          (fork (2, -3) leaf
                            (fork (1, -2) leaf
                              (fork (0, -2)
                                (fork (-2, -3) leaf
                                  (fork (-2, -4)
                                    (fork (-3, -4)
                                      (fork (-3, -3) leaf
                                        (fork (-4, -3)
                                          (fork (-4, -2) leaf
                                            (fork (-5, -2) leaf leaf)) leaf))
                                      (fork (-3, -5)
                                        (fork (-4, -5)
                                          (fork (-4, -4) leaf leaf) leaf)
                                        (fork (-2, -5)
                                          (fork (-2, -6) leaf
                                            (fork (-1, -6) leaf leaf)) leaf)))
                                    (fork (-1, -4)
                                      (fork (-1, -5)
                                        (fork (-2, -5) leaf
                                          (fork (-2, -6) leaf leaf))
                                        (fork (0, -5)
                                          (fork (0, -6) leaf
                                            (fork (1, -6) (fork (1, -7) leaf leaf) leaf)) leaf)) leaf)))
                                (fork (-1, -4) leaf
                                  (fork (-1, -5)
                                    (fork (-2, -5) leaf
                                      (fork (-2, -6) leaf leaf))
                                    (fork (0, -5)
                                      (fork (0, -6) leaf
                                        (fork (1, -6) (fork (1, -7) leaf leaf) leaf)) leaf)))))) leaf))) leaf)) leaf)))))))

end LangtonsAnt.RecordFront.Gated

