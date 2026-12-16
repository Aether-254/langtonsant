# Exact whole-bracket Hamming decoder through eight transitions

Import `QuietHueEight`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HueEight`. With Lean 4.36.0,
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHueDecode` and its transitive dependencies. The script uses a
fresh output directory and compares all public theorem axiom reports.
Verify the files with `sha256sum -c SHA256SUMS.txt`.

## Model and result

The snapshot-zero board is the reference. At each site count whether
the current coloring differs from that reference, not whether it is
black. Its hue is the ordered pair of x/y parities (true means even).
Take snapshots at a and z=a+L, enclosing L transitions [a,z) and
L+1 snapshots [a,z]. The observer receives:

* the clock origin (two parity bits of the initial position and one
  bit for whether the **initial heading axis** is vertical);
* the endpoint times a,z, the desired time i in [a,z] and the four
  difference counts by hue at each endpoint;
* one fixed-width auxiliary message reused for **all** i in the
  bracket. The encoder may know the orbit; the decoder gets no
  endpoint poses, turn colors, site lists or initial coloring.

For every L≤8, the exact worst-case number of whole auxiliary bits
for the total Hamming counts is max(0,L−4): zero through L=4, then
one, two, three, four. `minimum` quantifies over all starts a;
`sharp_at_six` proves the same answer already at a=6. More precisely,
`Capacity a z K` allows an arbitrary decoder for those endpoint times
and any one auxiliary symbol in [0,K) per finite initial state. The
symbol cannot vary with i. This is not the cost of answering a single
independently encoded question or of a variable-length code.

Even for an arbitrary (possibly infinite) initial board, `exact_code`
proves the upper bound with a single explicit decoder `decode`. Its
message `encode` packs the first max(0,L−4) query flags in increasing
time order, low bit first, making unused fields false. The uncompressed
`read` also reconstructs the four counts individually (`decoding`).

## Which bits matter

For hue C let t be its first clock slot at or after a. In [a,z) only
t and t+4 are possible. Use the starting count A through t and the
ending count B after the last query. Only when t+4<z does the hue
need an intermediate value for snapshots t+1,…,t+4:

* unequal A,B: (A+B)/2;
* both zero: 1;
* positive tie: A−1 if the first query site was already changed,
  A+1 otherwise.

`start_bit` identifies the flag with membership of that first site in
the difference set at a. `request` selects repeated hues with positive
ties, `need` also tests the interior window. `flip` shows that changing
just one flag from true to false raises the total by two exactly there.
`equivalent` proves that equality of the decoded total *throughout*
the bracket is equivalent to agreement on all requested flags. This
decoder property by itself does not assert that every combination
of flags can occur in a physical orbit.

## Physical witnesses and lower bound

`QuietEightRows` checks nine finite initial boards by kernel reduction
through at most 14 transitions. All start at the origin heading north.
At times 6 and 14 all have counts [2,2,1,1] in hue order
[(even,even),(odd,even),(odd,odd),(even,odd)]. Their **query** order
from 6 to 9 instead starts at (odd,odd) and cycles from there.
`individual` gives, for each of the four hues, a pair of these orbits
differing only in that one first-query flag among the four, with the
same eight endpoint numbers and clock. Their actual totals differ by
two in that hue's interior window and agree elsewhere in [6,14].

At z=11,12,13,14 suitable subfamilies keep both count vectors and
clock fixed and give respectively 2,3,5,9 distinct traces at the four
probe times 7,8,9,10. Each symbol yields just one such trace (`lower`),
forcing the stated bit counts. These are lower bounds on **alphabet
size**, not claims that the optimal cardinalities are 2,3,5,9.
No endpoint-pose equality is required or claimed, and no claim is
made for longer gaps or recovery of the intervening coloring.
