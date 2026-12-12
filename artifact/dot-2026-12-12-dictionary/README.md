# Dictionary-encoded resumable Lean kernel roster

The six lane columns repeat most of their wide masks. The dictionary
encoding stores the shared values once and packs short identifiers in
each row. The checker still operates on the exact decoded columns and
does not trust this compression or the external generator.

A full data tree has 117,907 rows, 54,669 distinct lane bitsets, and 922
proof chunks. Each proof chunk is split into four independent 32-row
kernel checks to lower memory use. Checks are compositional at both the
row-chunk and adjacent-interval boundaries. Only a successful final
`RosterDictFinal` check proves closure for the entire generated roster.

From the repository root with Lean 4.36.0, create a dedicated build area:

```sh
roster=artifact/dot-2026-12-12-roster
dict=artifact/dot-2026-12-12-dictionary
work=/absolute/path/to/dedicated-check-directory
mkdir -p "$work"
bash "$roster/run-search.sh" "$work/rows.tsv"
bash "$dict/build-deps.sh" "$work/deps"
python3 "$dict/make_roster_dict.py" "$work/rows.tsv" "$work/generated"
driver="$PWD/$dict/build_roster_dict.py"
(cd "$work/generated"; LEAN_PATH="$work/deps" python3 "$driver" --jobs 3)
```

Create the work directory before running the exporter. The generator
requires a fresh destination; to resume an interrupted proof use the
same unchanged files and rerun only the final command. The driver
validates source, result and dependency digests. It rejects unsuccessful
proof modules and forbidden axioms in audited output. No native proof
axiom is used. The whole evaluation has not been certified at the time
of this tool publication.
