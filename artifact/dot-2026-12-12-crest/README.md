# The two wall charges for full diagonal drift (3,−3)

Import `VaultCrest`. The namespace is `LangtonsAnt.RankPorts.Vault`.
There is **no upper bound on the period** and no assumption of minimality.

* `period_width h hd` gives **4W + 70 ≤ P** for each consistent word
  of drift (3,−3), transverse width W = max(x+y) − min(x+y).
* `diagonal_range hf h hx hy` handles a finite-support physical highway
  with both drift components of absolute value three. From the stated
  tail start T, the whole orbit lies in one closed interval of even
  width W with 4W + 70 ≤ P. Use x+y for opposite signs and x−y for
  equal signs. No chosen heading at T or restriction on T is needed.
* `width_at_most` and `short_diagonal_range`: P ≤ 146 gives W ≤ 18;
  P ≤ 138 gives W ≤ 16. These are necessary conditions, not existence
  or nonexistence claims at those periods.

## Proof

For a wall let C(d) count steps that increase distance from that wall
and begin at distance < d. In particular C(0)=0. The upper prefix
costs at least 1,2,6,8,19,28,36 at depths one through seven
(`top_charge`); the lower prefix costs at least 24 and 29 at depths
seven and eight (`bottom_seven`, `bottom_eight`). Each statement
requires enough span for that prefix, not a cap on the opposite wall.

`Triad*` sets up three translation lanes and the bounded difference
matrix search. Its reference bounded word serves to develop the port
calculus; the period-free proof does **not** obtain such a word by
shortening the physical one. Instead `VaultCore` to `VaultProof` use
the local clock from `VaultWall`. At depth d we select phases strictly
closer than d to the wall, and choose a cut outside them. A proposed
cheap prefix has d ≤ 8 and C(d) ≤ 28 + d. Its last crossing count R
satisfies C(d) − R ≥ d−1. Hence 2(C(d)+R)+4 ≤ 134 and C(d) ≤ 38.
These are precisely the window and packed-size conditions needed.
Stable order in a lane, four-tick gaps, and internal edge lags survive
compression. An unselected endpoint has no required compressed time:
the last row uses only port counts and shapes. The bound 134 here is
a **local clock size**, not the physical period. The two searches
are certified in `TriadTop` and `FloorChecked`; `VaultCover` and
`VaultBottom` give their symbolic interpretation.

For W ≥ 15 the two prefixes are disjoint and cost at least 65 together.
All W cuts together cost P/2. By `OddTransit`, visits to a strictly
interior odd x+y level cost at least four, or equivalently the two
adjacent cuts at even depth together cost at least four. The remaining
W−15 cuts thus cost at least 2(W−16)+1 since W is even. This gives
P ≥ 4W+68, sharpened by P ≡ 2 mod 4 to P ≥ 4W+70
(`overhead_paired`). For smaller even W, P ≥ 126 is already enough.
Only that last small-width case and the unconditional physical wrapper
use the independent lower bound from `DawnCertified`.

## Reproduction

Use the release Lean 4.36.0 toolchain. From the repository root:

    bash path/to/check.sh .

The script builds the nine external imports, then rebuilds this packet
in a temporary directory, checks 256 public theorem axiom reports, and
compares both generators' output to the staged files. Alternatively
pass `--direct` with all external dependencies already in LEAN_PATH.
The numerical replay is serial and can take tens of minutes or longer.

The generated pieces are `TriadCodes`, `TriadJob000`–`042`, `TriadTop`,
`FloorJob000`–`010`, `FloorChecked`, and the two order manifests.
The upper pass has 1,666 signatures at 828 keys, 4,204 prefixes and
5,936 matrix tests. The lower pass has 855 prefixes and 929 tests.
The generators use the Lean interpreter to choose data and partitions
only. Each actual leaf is proved using kernel reduction, and the
symbolic theorems do not trust either interpreter output or Python.
