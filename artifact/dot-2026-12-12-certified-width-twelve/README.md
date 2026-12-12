# Kernel certificate for eventual diagonal span twelve and thirteen

The exact board semantics are Langton's Ant on the integer lattice with
finitely many initially black cells. The input trajectory may have an
arbitrary finite transient. If it then remains in a diagonal strip with
span at most twelve or thirteen (difference of the transverse coordinates,
not the number of lattice levels), the resulting tail is the standard
104-step highway. This is not a general proof that a finite orbit enters
such a strip.

## Certificate

* At each east launch the four-row triangle verifies a necessary history
  condition. A vector checker tracks the possible leading columns and
  checks every packed right replay. Two outer rim bits are reconstructed
  from proved parity constraints for compact storage, with all decoded
  values checked against the mathematical obligations.
* An ordinary return strictly increases a bounded rank, or a projected
  return discards old columns and strictly increases the same rank. No
  infinite advance can avoid an embedded standard seed.
* The generated proof partitions 113,906 rows into 890 Lean chunks. A
  merged theorem discharges the checked roster and the final wrapper
  transports it to arbitrary finite prefixes, both strip sides and both
  arrival parities. The span-13 theorem discards a vertical rim.

## Reproduce

Use Lean 4.36.0 and run `bash check.sh <LEAN_PATH> <build-directory>`.
The prefix must contain the previously built artifact modules
`ProjectedControl`, `SpanTwelveClosure`, `BoardTraceResidue`,
`BoardTraceDistance`, `TenBits`, `TenPair`, `PassageUpperSpeed`, and their transitive imports. The driver
rebuilds the new checker, generates the compact table from C++ and Python,
verifies the raw table digest, checks every generated chunk with Lean,
and compiles the final public theorems. No native-computation axiom is
used, and the untrusted generators need not be accepted on faith.
