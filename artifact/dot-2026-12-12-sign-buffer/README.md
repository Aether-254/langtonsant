# Array-backed reader for the even-window parity observations

Import `SignTraceBuffer`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway.Reader.Buffer`.
With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using absolute
compiled paths for `SignTraceReader` and its transitive inputs.
Verify `sha256sum -c SHA256SUMS.txt`. Symbolic proofs only.

### Finite input, full rows and a single local answer

`Tape` is `Array (Array Bool)`. For k=floor((n−1)/4) with natural
subtraction, supply columns j=1,…,k at array indices j−1. Column j
holds the parities of **distinct queried sites** in [i,i+4j+2) for
every nonnegative i with i+4j+2≤L, in increasing i. A shift of the
start moves the whole box, not individual endpoints.

* `fromTape xs L m` returns a count array of length L+1−m. With
  L≥need(n), m≤n and the columns of an actual ant film, entry i is
  exactly the distinct-site count on [i,i+m) whenever i+m≤L.
  This includes m=0 at i=L. See `table_sites` and `table_size`.
* `readLocal xs n` needs only the finite tape and n. For a box
  starting at a of length H=max(n,need(n)), `localTape F a n`
  specifies the input. The decoder agrees with Reader.localSize
  on **any** film, and yields the exact count on [a,a+n) for ant
  films, by `reader_eq` and `local_sites`. In particular a consumer
  can substitute this array computation in Reader.KeepsUp.

Neither decoder uses an ant state, a head location, a read word or
a film oracle. The packing functions describe the observation
interface. Out-of-bounds reads have a default; no claim of ant
realizability or malformed-input rejection is made.

### Entry counts

For 0<k and 4k+1≤L the tape has kL−2k²−3k Boolean entries, or zero
when k=0 (`count_fields`; `slots` counts columns). In the local box
above, `local_count` gives zero entries for n≤4, ten entries for
5≤n≤8, and 6k² thereafter. The corresponding H is n, 15, and 8k+3.

The recurrence passes the last two count rows to each update.
At critical lengths it builds an initial-true candidate by pushes,
applies the runway test, and selects the candidate or its complement.
For an update from lengths m,m+1 to m+2≤L, the two source rows,
one candidate and the target have exactly 4L−4m−1 entries combined
(`row_entries`). Noncritical updates omit the candidate. All sizes
count mathematical entries, not bytes or an implementation's live
memory. No runtime, physical storage or optimality bound is claimed.
