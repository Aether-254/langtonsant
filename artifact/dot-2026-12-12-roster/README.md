# Bitset roster certificates for width-ten classification

One row represents an entire eastern suffix. Its six bitsets represent
up to 2,048 possible first-column masks at once. `transfer_sound` verifies
bit-parallel local transfers. `eventual_standard_of_rosterCheck` and
`eventual_standard_of_packed_blocks` reduce width-ten classification to
successful checks of a finite roster, with exact physical suffix replay.
No claims rely on the heuristic that produced the roster.

`bash artifact/dot-2026-12-12-roster/check.sh` verifies the semantic
modules with Lean 4.36.0. The symbolic generator is reproducible with
`bash artifact/dot-2026-12-12-roster/run-search.sh rows.tsv` (optional
output path). Its compiled run found **117,907** suffix rows, **54,008**
nonempty waiting lanes, and **301,473** nonempty eastern-launch lanes;
`rosterCheck` accepted. Export SHA-256:
`c14908c377b72432d1fd6cb65e854fa5070186ad2d9f62c353ac2bdbc67e7415`.
The export is about 178 MB, so it is generated on demand, not committed.

`make_roster_kernel.py rows.tsv generated/` emits bit-packed data and
independent Lean proof modules. Compile the RosterDataNNNN modules, then
RosterData, then RosterChunkNNNN, then RosterFinal in a Lean search path
including the semantic modules. `--only-chunk` emits only selected proof
chunks, for benchmarking. Successful chunk theorems are combined without
normalizing the entire checker as one term. The **complete** kernel
evaluation has not been run; the compiled executable result is not used
as a proof axiom. General diagonal strip capture is also unresolved.
