# Local verification run: Front A exhaustive n = 8

(produced by `python job3_front_a_sat.py --mode exhaustive --n 8 -j 8 --shards 256`,
 ~20 min on 8 cores; kept for handoff, not part of the delivered job scripts)

## Exact result over the whole matched constant-flow space

| quantity | value |
|---|---:|
| blocks in space (sigma = 0) | 3276100 |
| blocks analysed | 3276100 |
| exhaustive | True |

| status | count |
|---|---:|
| spatial_sat | 24828 |
| spatial_unsat | 936980 |
| zero_cycle_time | 2188028 |
| direction_conflict | 126264 |
| unmatched | 0 |

| slope (spatially feasible only) | count |
|---|---:|
| -1 | 16 |
| 0 | 11840 |
| 1 | 11840 |
| 1/2 | 1084 |
| 1/3 | 16 |
| 2 | 16 |
| 2/3 | 16 |

## Survivor counts

| reading | count |
|---|---:|
| survives (b) and (c) (a215 `joint_sat`) | 8 |
| survives exactly one of (b),(c) | 2746 |
|   only (b) clear | 2312 |
|   only (c) clear | 434 |
| survives (b) or (c) | 2754 |
| survives neither | 22074 |

## All 8 joint survivors (defect (0,0), constant flow)

```
slope 0  defect [0, 0]  cuts [6]  cycles 4  tight_edges 18  beta_conflicts 0  secondary True  certificate None
  10001101
  00101101
  01111000
  01101100
displacements [[0, 2], [0, 2], [0, -2], [0, -2]]
```

```
slope 1  defect [0, 0]  cuts [6]  cycles 4  tight_edges 18  beta_conflicts 0  secondary True  certificate None
  01111000
  01101100
  11010010
  01110010
displacements [[2, 2], [2, 2], [-2, -2], [-2, -2]]
```

```
slope 1  defect [0, 0]  cuts [6]  cycles 4  tight_edges 18  beta_conflicts 0  secondary True  certificate None
  01101100
  01111000
  01110010
  11010010
displacements [[2, 2], [2, 2], [-2, -2], [-2, -2]]
```

```
slope 0  defect [0, 0]  cuts [6]  cycles 4  tight_edges 18  beta_conflicts 0  secondary True  certificate None
  00101101
  10001101
  01101100
  01111000
displacements [[0, 2], [0, 2], [0, -2], [0, -2]]
```

```
slope 0  defect [0, 0]  cuts [2]  cycles 4  tight_edges 22  beta_conflicts 0  secondary True  certificate None
  01100011
  01001011
  00011110
  00011011
displacements [[0, -2], [0, -2], [0, 2], [0, 2]]
```

```
slope 0  defect [0, 0]  cuts [2]  cycles 4  tight_edges 22  beta_conflicts 0  secondary True  certificate None
  01001011
  01100011
  00011011
  00011110
displacements [[0, -2], [0, -2], [0, 2], [0, 2]]
```

```
slope 1  defect [0, 0]  cuts [2]  cycles 4  tight_edges 22  beta_conflicts 0  secondary True  certificate None
  00011110
  00011011
  10110100
  10011100
displacements [[-2, -2], [-2, -2], [2, 2], [2, 2]]
```

```
slope 1  defect [0, 0]  cuts [2]  cycles 4  tight_edges 22  beta_conflicts 0  secondary True  certificate None
  00011011
  00011110
  10011100
  10110100
displacements [[-2, -2], [-2, -2], [2, 2], [2, 2]]
```

