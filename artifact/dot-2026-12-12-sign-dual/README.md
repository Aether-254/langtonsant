# Decoding standard phase from two reset delays

Import `SignTraceDual`, namespace `LangtonsAnt.SignTrace.Pulse.Decode`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying absolute
compiled paths for `SignTracePulse` and dependencies. The script rebuilds
eight modules in a fresh folder and compares the axiom audit. Check files
with `sha256sum -c SHA256SUMS.txt`.

## Experiment

Assume a standard suffix beginning at canonical phase zero at U. At t
the full coloring is reset as reference. A delay is zero for no future
query of a site black at t; otherwise it is **one past the last such
query, minus t**. The second reset uses its own coloring at t+g.

The observer gets the two delays in order and a fixed, known spacing
g≥0. The start phase is unknown; no absolute start index, phase origin,
pose or other observations are inputs. `Active s t` requires some
positive physical translation already from t. This includes t≥U and
can start earlier. `sample` and `observe` recover phase (t−U) mod 104.
That phase determines the entire read tape from t, not absolute positions.

## Exact spacings and labels

`spacing` and `unassisted` prove the pair alone succeeds on **all**
phases exactly outside these residues of g modulo 104:

    0, 1, 9, 10, 18, 19, 20, 84, 85, 86, 94, 95, 103.

The smallest usable spacing is 2 (`skip`); consecutive delay windows
work iff their length is at least 3 (`window`). E.g. phases 14 and 15
both begin with the pair (168,168) at spacing 1.

| g mod 104 | Minimum label alphabet | Minimum extra fixed bits |
| --- | ---: | ---: |
| 0, 19, 85 | 3 | 2 |
| Other excluded residues | 2 | 1 |
| All remaining residues | 1 | 0 |

`recover g x y r` is executable. For first phase i the label is
r=i mod `cap g`, hence zero at a good spacing. `correct` and `invalid`
give exact success and rejection conditions. The only flat transitions
of the relative delay start at 14,15,24,33,34. Ambiguity is possible
precisely when two such starts are separated by g modulo 104. `clash`
and `triple_clash` give explicit adjacent pairs and triples.

`symbols` and `fixed_width` prove both bounds on **each single standard
orbit**. At fixed g all candidate first phases actually occur at times
U+i for 0≤i<104 (`realizes`). The lower bound compares those alternative
unknown start times on that orbit, with the same known g in each case.
The label may even depend on the absolute start time. This does not
bound adaptive observations, variable-length messages or experiments
where more data, such as the phase origin and current index, are given.
