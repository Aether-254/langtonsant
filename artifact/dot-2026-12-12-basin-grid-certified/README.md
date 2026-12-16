# Common axial lines beyond any prescribed finite set

Import `BasinGridCertified`, namespace `LangtonsAnt.Basin.Grid`.
The two short declarations specialize `BasinGridRemote` and
`BasinGridReport` to the checked `BasinOctCertified` launch tables.

For every finite-support starting state, any finite list F and any
time T, `eight_outside hf F T` provides T ≤ i < j with both head
positions outside F, on one common horizontal or vertical line,
separated by **at least eight** along it. The weaker `eight_after`
drops the list. There is no waiting-time bound, no claim that the
sites are consecutive, and no assumption of a translating tail.

Use Lean 4.36.0; put the separately checked Oct output directory
before the symbolic build directory (containing `BasinGridRemote`
and dependencies). From this package:

```bash
prior="$oct_output:$symbolic_path"
out="$(mktemp -d)"
bash check.sh "$prior" "$out"
export LEAN_PATH="$out:$prior"
```

Paths in the example are absolute. The check uses the two prior
proofs directly, with no new numerical search.
