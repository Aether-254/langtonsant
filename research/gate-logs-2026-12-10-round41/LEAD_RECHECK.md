# Lead independent re-gate, round 41 (freshSession 2026-12-10 21:49 +08:00)

Purpose: this is a *new session*. Round 40's verdicts were produced by a previous
session's Lead. Nothing below was taken on trust from `CAMPAIGN_STATE.md`; every
row is a fresh compile of the bytes on disk, run by this session.

Command (identical for every row):

    LP="/root/langtonsant/.lake/build/lib/lean:$(find /root/langtonsant/scratch-codex -name '*.olean' -printf '%h\n' | sort -u | tr '\n' ':')"
    env LEAN_PATH="$LP" /usr/local/bin/lean -M1536 -DwarningAsError=true <file>

| Module | md5 (16) | EXIT | rows | zero-axiom rows | choice | sorryAx | ofReduceBool | err/warn/memcap |
| :--- | :--- | :-: | -: | -: | -: | -: | -: | :--- |
| persist-a-width/A317...Symbolic | af6c36f75e6aee55 | 0 | 13 | 0 | 0 | 0 | 0 | 0/0/0 |
| persist-a-width/A314...Thirteen | 36dc2a953dd67dee | 0 | 26 | 7 | 12 | 0 | 0 | 0/0/0 |
| persist-a-width/A318...CollapseRange | 3eaa010183a9144d | 0 | 19 | 2 | 0 | 0 | 0 | 0/0/0 |
| persist-bprime/BP154BallotFirstPassage | e62ceb044d6d26f1 | 0 | 14 | 0 | 0 | 0 | 0 | 0/0/0 |
| persist-c/Round151...ElevenStepLaw | 7d4ee5d677f0edc0 | 0 | 15 | 3 | 4 | 0 | 0 | 0/0/0 |
| persist-c/.../CaseI109...ExcessStep | 33788f72f0ff7bcf | 0 | 8 | 4 | 2 | 0 | 0 | 0/0/0 |
| persist-b/S117TraceConcatDecomposition | de59213bceb73a2f | 0 | 11 | 0 | 0 | 0 | 0 | 0/0/0 |
| persist-d/CaseI110...ExcessClosed | cdb6eb919ff10a9f | 0 | 37 | 5 | 0 | 0 | 0 | 0/0/0 |

**8/8 reproduce round 40's recorded table exactly**, including the two rows whose
honest outcome is "zero axiom-free rows" (S117, BP154) and the 12 inherited
`Classical.choice` rows in A314 (inherited from the imported list/filter toolkit,
not written in the file). md5 identical before and after every compile.

## One engineering fact worth carrying forward

`LEAN_PATH` cannot be a short list. A317 imports A311 -> A229WidthParityMaster,
which lives only in `scratch-codex/audit-vNN/build/`, and A314 additionally needs
`S61DiagonalMasterV4` from `scratch-codex/audit-v13..v24/build/`. There are
**31 distinct olean directories** under `scratch-codex/`. The one-liner above
enumerates all of them and is the recipe every round-41 lane was given verbatim.
Two attempted gates failed before this was found (A317: unknown module prefix
'A229WidthParityMaster'; A314: unknown module prefix 'S61DiagonalMasterV4') --
recorded because the failure mode looks like a broken module and is not.

## Lane-dir inference trap

`lean` was run from `/root/langtonsant` with the file path
`scratch-codex/<lane>/<File>.lean`, *not* from inside the lane directory. Both
work, but the lane dir must still be on `LEAN_PATH` for sibling imports.
