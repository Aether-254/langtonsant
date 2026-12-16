# Isolating the crown rays

Standalone Lean 4.36.0 check from the repo root:

    lean -M1536 -DwarningAsError=true research/CrownIsolation.lean

Base: upstream 1095ebaff1a5df743930280f94917dd046b7e4a0, extracted
from local Git objects without switching the bd69ecf checkout.
This arithmetic file takes the four fields of
`LangtonsAnt.Oblique.CrownIsolation.Costs` as hypotheses. Its companion
`CrownIsolationTube.lean` supplies them from the checked upstream
theorems on genuine trajectories. No orbit existence follows.

For e=min(a,b), c=|a-b|>0, retain d=gcd(2e,c) in both opposing
inequalities. If c>=3d the costs contradict 7W<=102e. If c=2d
then c divides 4e, so even the narrow steep interval forces 4e=32c.
For c=d, c divides 2e; the only surviving quotients are 7,8 on
the shallow side and 14,15,16 on the steep side. Do not drop 14:
the steep (8,7,102) endpoint passes all four tests.

Outside the (4,5) and (9,8) rays, 15W>=218e; equality requires a
multiple of (17,15,218). Below 102/7 the latter is the only remaining
direction after those two exclusions. At 102/7 two more directions
enter: (7,9) and (8,7). All five minimal triples pass Costs by kernel
reduction, so stronger exclusions require additional dynamical input.

For positive unequal a,b, finite support hf and h : Tube s T a b B W,
`Tube.isolation_costs` uses the actual `CrownCertified` dependency:

    ⟨h.wall_cost ha hb hn hf, h.gap_price ha hb hn hf,
     fun hab => h.crown_price ha hab hf,
     fun hba => h.first_exit_price hb hba hf⟩

`Tube.crown_rays`, `Tube.away_from_crown` and
`consistent_away_from_crown` checked with the original certificates.
The `CrownAudit` output matched its upstream `axioms.txt` byte for byte.
To rebuild that checkpoint in an empty directory under .lake:

    python3 -I research/replay/run.py crown --jobs 2

The crown rays are no longer candidate equalities for real trajectories:
the stronger `BrinkFascia.lean` checkpoint gives 3W >= 46e and rules
out both at the old threshold. The arithmetic examples above remain
useful tests that the four earlier inequalities alone cannot do so.
