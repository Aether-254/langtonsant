# Two-column frontier certificate at diagonal span fourteen

For a finite orbit prefix contained in the aligned band
`B ≤ x+y ≤ B+14`, begin strictly to the west of column `X-5`
and require every initial cell at or east of `X-5` to be white.
As long as the prefix stays at or west of `X`, at most **17**
completed west returns from `X` are possible. There is no western
endpoint assumption for this numerical limit. At the first arrival
in column `X+1`, the number of east entries into `X` is at most
**18**, including the final entry into `X` before that departure.

At an endpoint strictly west of `X`, there are 354 candidate
masks of the column `X` in the verified overapproximation, and if
there were 17 completed returns its mask must be `0x5688`. For
arrival levels `B,B+2,…,B+14`, the individual quotas are
`[0,0,2,2,4,5,3,1]`. Making the initial white margin ten columns
rather than five excludes the isolated `0x18` endpoint, leaving
353 masks. Neither mask counts nor equality conditions assert
that every candidate is physically realizable. The alignment
condition is `(B+1) % 2 = axisParity s`, so the horizontal
arrivals occur at even relative levels.

The local certificate follows the penultimate and exposed
columns and a finite record of the preceding western episode.
Its finite state lists are proposed by an untrusted generator
and checked in 170 kernel proof batches. It improves the
one-column 21-return bound, not the general width-fourteen
conjecture.

## Replay

Use Lean 4.36.0 and Python 3 with the precompiled transitive
dependencies of the published `energy-window`, `western-episode`,
`paired-replay`, `projected-control`, and `exposed-lift` packets
on `LEAN_PATH`. In particular, use `WesternGate` built against
the published `WesternEpisode`, and `ExposedGrammar`.

```sh
sha256sum -c SHA256SUMS.txt
python3 -B check_duet.py --out /path/to/empty/replay --memory 1260
```

The generated source manifest has SHA256
`39133d49e4ebb4bd8699602a9e9d08098fd455051e29666ee168f799d2d9540e`.
Import `DuetPhysical`. In the
`LangtonsAnt.ExposedColumn.Duet.Certified` namespace, the main
statements are `endpoint`, `endpoint353`, `capacity17`, and
`record18`.
