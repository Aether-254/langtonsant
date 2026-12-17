# Channel: sharp exterior axial separation

`import BasinChannelCertified`, namespace
`LangtonsAnt.Basin.Cape.Channel`.

* `sharp (k : Nat) : Cape.Universal k ↔ k ≤ 10`
* `ten : Cape.Universal 10`
* `outside hf F T` supplies the particular pair at threshold 10.

Here `Cape.Universal k` says that **for every** initial state `s`
whose initial board has finite black support, **every** finite list
`F : List Point` and **every** time cutoff `T : Nat`, there exist
times `T ≤ i < j` such that the two query sites
`p = (run s i).pos` and `u = (run s j).pos` are both outside
`F` and satisfy `Cape.Apart k p u`: either they have the same
x-coordinate and differ by at least k in y, or they have the same
y-coordinate and differ by at least k in x (absolute differences).
The pair and the selected axis may depend on s, F and T.

The lower bound combines both independently checked signed
rebound obstructions via `BasinChannelReport.threshold` (theorem
`Cape.Channel.threshold`). For the upper bound `Cape.upper` uses
a finite-support standard-track seed with **no** such pair at
distance at least 11 at any two times. The endpoint is sharp for
this universal guarantee, not a bound on all separations in every
orbit. There is no requirement of periodicity, no effective
deadline for finding the pair, and no conclusion that both axes
must qualify, the distance must equal 10, or all orbits become
standard.

## Reproduce

Use Lean 4.36.0, Python 3 and GNU coreutils. First build the two
signed packets according to their READMEs, retaining the absolute
paths to their checked output directories. Their direct prerequisites
are `BasinChannelPlan` and `BasinChannelReport`. Their
`SHA256SUMS.txt` digests are:

* `BasinChannelLower`: `49393a50c8000f23b7e4e3b528ceac2129d5d2633040fa8474e150c1f9c619fc`
* `BasinChannelUpper`: `b78df93cf13a84c337a25a6a7ed1f769c65c9899e77b182c4cd12471cd053c15`

From this directory, where `prior` is the same absolute prerequisite
LEAN_PATH used for those builds and `out` is a fresh absolute path:

```sh
bash check.sh "$lower:$upper:$prior" "$out"
export LEAN_PATH="$out:$lower:$upper:$prior"
```

The wrapper contains no further numerical search. The replay
checks the source manifest, builds just the wrapper and axiom
audit with `-j1 -M1470 -DwarningAsError=true`, and compares the
three reports against the pinned exact audit digest. Only
`propext`, `Classical.choice` and `Quot.sound` occur.
The accepted two-module build used 2.501 CPU seconds in total
and peak child RSS 1,331,708 KiB. Allow 1.5 GiB of available RAM
plus system headroom; the script checks for 1.5 GiB free disk
before each module.
