# Eighteen twenty-ninths at the minimum translating cap

J is the least translating cap. A low snapshot has at most J
currently black sites queried now or later. In
`LangtonsAnt.Bilateral.Active.SpiralRate`, let x be the number
of distinct sampled low times in an interval of length n.

* On a translating suffix `suffix_bound` gives **29x ≤ 18n+33**.
  No additive correction is required for a whole period.
* For arbitrary sources `price` and `additive` give uniform slope
  18/29 with an existential additive constant. `below_five`
  strictly improves 5/8, without a sharpness claim.

## Why a bounded group suffices

Price a piece by 18·length−29·hits. For the earlier 5/8 greedy
rule, a strictly cheaper piece has price at least +2. The only
other choices are E=AAB (8 positions, price at least −1) and
F=AAABAB (16 positions, at least −2). A denotes a low pair;
B starts with an isolated low and requires the next low two
steps later.

After F, stop at an isolated low block, or after A followed by
such a block, or after two As and an isolated low block extended
by a miss or another isolated low block. FAAA and FEA cannot
occur. This earns at least +3 within ten positions. Thus F plus
its continuation earns at least +1. Since EE is impossible, E
too can be paid in full, using at most 8+16+10=34 positions.
Every start is covered. The end correction uses the earlier
5/8 inequality on any remainder of length below 34.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveTurnsDeep` and its dependencies. Both modules are rebuilt
and all 17 theorem axiom reports compared exactly.
