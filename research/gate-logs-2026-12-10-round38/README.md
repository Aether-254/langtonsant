# Round-38 gate logs — provenance, written *after the fact* (D9 fix)

This README did not exist until round 39. Round-38's own LANE/F10 flagged that a reader
opening this directory first had no way to tell who compiled what — which is exactly the
round-38 D1 defect. It is written now, and it states the limit of its own evidence.

| log | provenance as decidable **from the bytes** | what the record claims | rows |
| :--- | :--- | :--- | -: |
| `lead_gate_S114LayerTablePeriodOneExclusion.log` | `AMBIGUOUS` — no in-file marker | Lead's round-38 closeout (`CAMPAIGN_STATE:7940`-era text) says "gated by me on the bytes, 1 s"; the `lead_gate_` **filename** is the Lead's own label, not proof | 15/15, 7 axiom-free |
| `lead_gate_S115CandidateGeomSufficiencyProbe.log` | `AMBIGUOUS` — no in-file marker | same | 23/23, 5 axiom-free |
| `gate_A312CutFreeEightDeficitIdentity.log` | `AMBIGUOUS` — no in-file marker | round-38 closeout calls it the P2 acceptance | 16/16, 11 axiom-free |

**Why all three say `AMBIGUOUS` and not `LEAD`.** `scripts/gate_one.sh:14` writes every
producer's output to the *same* path `/tmp/gate_<Module>.log`, and a Lean log carries no
producer field. A filename prefix is a claim made by the person who renamed the file, not
a property of its contents. Round 38's D1 was therefore right about the *mechanism* and
wrong about the *number of affected rows* (two, not four) — both were already corrected.

**Process fix, effective round 39.** A Lead gate now embeds its own command and time as a
header line inside the log (`# LEAD-GATE <module> <iso-time> <exe> -M1536 ...`), so that a
future reader can decide provenance from bytes alone. The round-39 logs predate that fix
and rely on their README instead; from round 40 on, a log without the header line must be
read as `AMBIGUOUS` no matter what it is called.
