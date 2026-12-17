# Eight thirteenths at the least translating cap

J is the **least** cap permitting an immediate translator. A
low snapshot has at most J black sites queried now or later.
In `LangtonsAnt.Bilateral.Active.SpiralEight`, x counts distinct
sampled low times in an interval of length n.

* `suffix_bound`: **13x ≤ 8n+17** on a translating suffix.
* `period`: no additive correction on one positive translating
  period from time zero.
* `price`, `additive`, `strict`: the same slope uniformly applies
  to every source, with an existential additive constant, and
  strictly improves 18/29. No sharpness claim.

## Grouping argument

Price each length-m piece with hit bound x by 8m−13x. A is a
low pair (three positions), B an isolated low with a successor
low at lag two. No B is used for geometry unless the successor
is proved. If absent, the missed position can be charged instead.

Without two leading As, a price of at least +1 is available in
five positions. G=AAABB costs at least zero and cannot be followed
by AA, so earns +1 including its continuation. F=AAABAB needs two
units, but FAAA, FABA, FEA and FEBAA are impossible; its next
15 positions supply at least three on a suitable prefix. Thus
within 31 positions there is a +1 piece unless E=AAB occurs.
E costs at least −1 and cannot be followed by another E. This
gives a nonnegative price within 39 positions from any start.

Only full chosen blocks are removed, and the earlier explicit
5/8 bound controls the remainder. Whole periods use repetition
before removing the fixed end correction.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveTurnsBridge` and its dependencies. Both modules are rebuilt
and all 18 theorem axiom reports compared exactly.
