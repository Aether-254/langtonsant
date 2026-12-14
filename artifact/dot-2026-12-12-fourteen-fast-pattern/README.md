# A faster kernel checker for visible patterns

For the same pattern record, `Pattern.fastValid_eq` proves exact
equality of the old and fast validators. The fast checker uses Nat
pair and height coordinates during ordinary reads. It uses the old
Int representation only on a terminal boundary crossing or for odd
out-of-domain entry heights. `all_valid_of_fast` accepts a list
certified by the fast checker.

An observed gate-free benchmark on a deterministic sample of 128
extracted research records (12,218 reads) passed kernel reduction in
about 11 seconds at a 1750 MiB cap. The original checker hit its kernel
memory cap on that same sample after about 37 seconds. This is one
benchmark, not a performance guarantee or a closed-control theorem.

`FourteenSparseBits` verifies explicit sparse covers and least/greatest
selected indices without repeatedly evaluating a large Nat logarithm.

Use Lean 4.36.0 with an absolute prerequisite path containing the
compiled fourteen-patterns packet and its dependencies:
`bash check.sh "$LEAN_PATH"`.
