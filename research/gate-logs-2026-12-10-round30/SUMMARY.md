# Round-30 gate archive — five late gates, two independent paths

GATE_TOOL=manual-by-lead + scripts/gate_round30.py (cross-check)
GATE_ROUND=30
DATE=2026-12-10 09:45..09:52 (+08:00)

Command used for every module (2-slot flock wrapper, `-M1536 -DwarningAsError=true`):

    LEAN_PATH="<.lake/build/lib/lean>:<audit-v21/build>:<persist-a-width>:<persist-b>:<persist-bprime>:<persist-c>:<persist-d>"
    /usr/local/bin/lean -M1536 -DwarningAsError=true <file>

| module | lines | targets | printed | zero-axiom | EXIT | err | warn | memcap | sorryAx | md5 (before == after) | verdict |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: | -: | :--- | :--- |
| A297CutFreeDensityThreePoints | 155 | 11 | 11 | 2 | 0 | 0 | 0 | 0 | 0 | 36008f94bb33fa2f463b72dd4c586057 | PASS |
| BP144TurnAnglePopcountIdentity | 296 | 15 | 15 | 3 | 0 | 0 | 0 | 0 | 0 | 8869aef73303c306bbcbf9022b6649ec | PASS |
| S103SurvivorPopcountParity | 236 | 14 | 14 | 6 | 0 | 0 | 0 | 0 | 0 | a066a87d5887b4ff65a872339f8cfa79 | PASS |
| S104TraceDriftConcatSplit | 508 | 39 | 39 | 20 | 0 | 0 | 0 | 0 | 0 | 2831c47e8aefbb990028f88e9f826a7c | PASS |
| Round140RankUsedFiniteWindowGate | 306 | 12 | 12 | 7 | 0 | 0 | 0 | 0 | 0 | 746740c5a4a2e546ad26976b15916b83 | PASS |

Notes that must not be lost:
1. `printed` counts BOTH output forms: `depends on axioms:` AND `does not depend on any
   axioms`. A `grep 'depends on axioms' | wc -l` under-counts `zero-axiom` by 2 on A297.
2. Cross-check command and result (evidence, not memory):
   `python3 scripts/gate_round30.py --modules <the five> --archive /tmp/gate31`
   -> `GATE_VERDICT=ALL_PASS`, `all_pass=5 partial=0 rejected=0 failed=0 missing=0`,
   `defs_prop=0/0`, `UNPRINTED=0`, md5 identical on every row.
3. `A297_independent_python_check.py` is a from-scratch re-implementation of the
   A296 transport (`evOd` / `toBlock` / `Row.ones,sgn,zeros` / `eA,oA` / `A234.pref` /
   `MatchAt`) reading the definitions from source. It reproduces 48 / 172 / 688 for
   L = 6 / 8 / 10, which is the independent confirmation that A296's prose value
   `43` at `L = 6` was wrong and that `43/64` is the `L = 8, 10` plateau.
4. `sorryAx` is counted in the LEAN LOG only; source `grep sorry` hits in these files are
   header prose.
5. No `.olean` was required as evidence: a successful `lean <file>` here leaves none beside
   the module (standing note from round 30, P7).
