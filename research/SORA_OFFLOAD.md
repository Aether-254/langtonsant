# Sora offload runbook (verified 2026-12-09)

`ssh sora` = root@10.144.92.162 (ZeroTier direct, ~30 ms, **~30% packet loss** -> use rsync/aria2, never bare scp for big files).
Hardware: 8 vCPU, 7.7 GiB RAM, 38 GB disk (32 GB free). Shiro stays the T3/Pi control node; Sora is the compute node.

## What is installed and verified
| Item | State |
| :-- | :-- |
| Lean 4.36.0 | `/root/lean-4.36.0-linux`, sha256 of bin/lean, bin/lake, libleanshared.so, libInit_shared.so **identical to Shiro** |
| `lean` wrapper | `/usr/local/bin/lean`, 3-slot flock gate (3 x -M1536 ~ 4.5 GiB). Use it as on Shiro: `lean -M1536 -DwarningAsError=true F.lean` |
| Repo | `/root/langtonsant`, shallow clone of `release/v0.1-2026-12-08` @ 01d3b44 (same commit as Shiro). Public HTTPS pull works |
| SAT | `kissat 4.0.4` (built from source), `cadical 1.7.3` (apt); both smoke-tested SAT + UNSAT |
| Python | python3 + numpy 1.26 / scipy 1.11 / sympy 1.12, gcc 13.3, make, cmake |
| apt | switched to USTC mirror (archive.ubuntu.com is unreliable from Sora) |

## Limits (be honest about them)
- `scratch-codex/` (3.7 GB) and any untracked file are **NOT** on Sora. A job that imports from `scratch-codex/persist-*` must have that directory rsynced first:
  `rsync -az --partial --timeout=60 /root/langtonsant/scratch-codex/persist-d/ sora:/root/langtonsant/scratch-codex/persist-d/`
- No `.lake/build` on Sora: modules importing other repo modules need their .olean built first, or LEAN_PATH pointed at rsynced build dirs.
- Good fit for Sora now: kissat/cadical runs, Python enumeration/census, C probes (gcc), standalone Lean files (e.g. LangtonsAnt.lean compiles in 1.3 s, 1.0 GB RSS).
- Trust boundary unchanged: Sora results are *computation evidence*; a Lean claim still counts only after the same `-DwarningAsError=true` + `#print axioms` gate. Do not add axiom/sorry.


## ⚠ MEASURED throughput (Lead test `2026-12-09`, do not plan without this)

| Transfer | Size | Wall time | Effective |
|---|---:|---:|---:|
| `rsync -az --partial scratch-codex/persist-bprime/` | 131 MB | **52 min 31 s** | **~42 KB/s** |

The ZeroTier link plus ~30% loss makes bulk sync **1–2 orders of magnitude slower than `rsync` on a clean LAN**. Consequences:

1. **Never sync a tree.** `scratch-codex/` is 3.7 GB → at this rate that is *days*.
2. **Ship scripts, not artifacts.** A pure-Python probe is a few KB and arrives instantly. `.olean`s are the expensive part; the 82 that already landed in `persist-bprime` are enough for that directory.
3. **Prefer jobs that need no repo data at all.** Everything self-contained (`stdlib` Python over an embedded table, `gcc` probe, `kissat` on a CNF you generate locally) is ideal.
4. If a Lean gate really must run on Sora, sync **one** directory once, then keep it (it is now resident: `/root/langtonsant/scratch-codex/persist-bprime`, 131 MB + 82 oleans) and reuse it rather than re-syncing.
5. Everything else stays as written: `--partial`, detached `nohup setsid`, results back to `research/sora-results/`, Lean ≤3 / CPU ≤8, and **Sora output is computation evidence only** — a Lean claim counts only after the normal `-M1536 -DwarningAsError=true` + `#print axioms` gate.

## Dispatch pattern
```bash
# run detached on Sora, log there, pull result back
ssh sora 'cd /root/langtonsant && nohup setsid kissat --unsat X.cnf > X.out 2>&1 < /dev/null &'
rsync -az --partial sora:/root/langtonsant/X.out /root/langtonsant/research/sora-results/
```
Keep <= 3 concurrent Lean jobs and <= 8 CPU-bound jobs on Sora.
