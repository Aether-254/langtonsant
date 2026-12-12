import MotifVerifier

/-!
# Checked compressed table

The trie contains only proposed potential indices, keyed by the most recent
projected steps in reverse chronological order. Any proposed indexing may
be used: the verifier, not the origin of this table, proves every edge.
-/

namespace LangtonsAnt.S120.Motif

def table : Trie :=
  (.fork
    (.fork
      (.fork
        (.fork
          (.leaf 20)
          (.fork
            (.fork (.fork (.leaf 18) (.leaf 17)) (.leaf 17))
            (.fork
              (.fork (.leaf 17) (.fork (.leaf 17) (.leaf 19)))
              (.leaf 17))))
        (.fork
          (.fork
            (.fork
              (.fork (.leaf 15) (.leaf 14))
              (.fork
                (.leaf 12)
                (.fork (.leaf 12) (.fork (.leaf 13) (.leaf 12)))))
            (.fork
              (.leaf 12)
              (.fork
                (.fork
                  (.fork (.fork (.leaf 13) (.leaf 12)) (.leaf 12))
                  (.leaf 12))
                (.leaf 12))))
          (.fork
            (.fork (.leaf 13) (.fork (.leaf 13) (.leaf 18)))
            (.fork (.leaf 18) (.leaf 13)))))
      (.fork
        (.fork
          (.fork
            (.fork (.leaf 11) (.leaf 10))
            (.fork (.leaf 8) (.fork (.leaf 8) (.fork (.leaf 9) (.leaf 8)))))
          (.fork
            (.leaf 8)
            (.fork
              (.fork (.fork (.fork (.leaf 9) (.leaf 8)) (.leaf 8)) (.leaf 8))
              (.leaf 8))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.leaf 18)
                (.fork
                  (.fork (.fork (.leaf 13) (.leaf 12)) (.leaf 12))
                  (.leaf 12)))
              (.leaf 12))
            (.fork (.leaf 9) (.leaf 16)))
          (.fork
            (.fork
              (.fork
                (.leaf 12)
                (.fork
                  (.fork
                    (.fork (.fork (.leaf 13) (.leaf 12)) (.leaf 12))
                    (.leaf 12))
                  (.leaf 12)))
              (.leaf 12))
            (.leaf 9)))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.leaf 7)
            (.fork
              (.fork (.fork (.leaf 5) (.leaf 4)) (.leaf 4))
              (.fork (.fork (.leaf 4) (.fork (.leaf 4) (.leaf 6))) (.leaf 4))))
          (.fork
            (.fork
              (.fork (.fork (.leaf 3) (.leaf 2)) (.leaf 0))
              (.fork
                (.leaf 0)
                (.fork
                  (.fork (.fork (.fork (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 0))
                  (.leaf 0))))
            (.fork (.leaf 1) (.fork (.leaf 5) (.leaf 1)))))
        (.fork
          (.leaf 0)
          (.fork
            (.fork
              (.fork
                (.fork
                  (.leaf 5)
                  (.fork (.fork (.fork (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                (.leaf 0))
              (.leaf 0))
            (.fork
              (.fork
                (.fork
                  (.leaf 0)
                  (.fork
                    (.fork (.fork (.fork (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                    (.leaf 0)))
                (.leaf 0))
              (.leaf 0)))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf 24)
              (.fork
                (.fork (.fork (.leaf 22) (.leaf 21)) (.leaf 21))
                (.leaf 21)))
            (.fork
              (.fork
                (.fork (.fork (.leaf 5) (.leaf 4)) (.leaf 0))
                (.fork
                  (.leaf 0)
                  (.fork
                    (.fork (.fork (.fork (.leaf 4) (.leaf 0)) (.leaf 0)) (.leaf 0))
                    (.leaf 0))))
              (.leaf 0)))
          (.fork
            (.leaf 0)
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.leaf 23)
                    (.fork (.fork (.fork (.leaf 4) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                  (.leaf 0))
                (.leaf 0))
              (.fork
                (.fork
                  (.fork
                    (.leaf 0)
                    (.fork
                      (.fork (.fork (.fork (.leaf 23) (.leaf 0)) (.leaf 0)) (.leaf 0))
                      (.leaf 0)))
                  (.leaf 0))
                (.leaf 0)))))
        (.fork
          (.fork
            (.fork
              (.leaf 0)
              (.fork
                (.fork
                  (.fork (.fork (.leaf 22) (.leaf 21)) (.leaf 0))
                  (.fork
                    (.leaf 0)
                    (.fork
                      (.fork (.fork (.fork (.leaf 21) (.leaf 0)) (.leaf 0)) (.leaf 0))
                      (.leaf 0))))
                (.leaf 0)))
            (.fork
              (.leaf 0)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 0)
                      (.fork (.fork (.fork (.leaf 21) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.leaf 0))))
          (.leaf 0)))))

theorem table_height : table.height ≤ 13 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem table_checked (u v : Bool) : verify table u v = true := by
  cases u <;> cases v <;> decide +kernel

end LangtonsAnt.S120.Motif
