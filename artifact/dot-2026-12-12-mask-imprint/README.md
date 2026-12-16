# Terminal stamp equivalence on every certified compressed circuit

Entry point `import ImprintCheck`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Imprint`.
Provide **AuditWitness** and dependencies to `bash check.sh PATH`.
No numerical graph or chart is evaluated.

Set m = shrink l, L = 2·half |m| and P = Lk. For **any**
`Circuit (advance m) z k`, successful or not, `exactly` proves the
Boolean equality of `replay m z k` and the original historical stamp:
the mask contains true and the original `seen` test succeeds.
The old implementation is unchanged and still available. There is
no equivalence claimed for an arbitrary vertex, an arbitrary trial k
or a repeated spelling used without normalization.

## What the new test computes

1. Read just the first P colors of the vertex seed.
2. Rotate that ordered spelling by the actual `stampAt m k`
   (P + (L − anchor m − 1)), not by the launch offset alone.
3. Follow its turns twice from the origin with a one-point geometric
   box. Compare the second lap's P marks literally with the first P
   bits of m repeated from zero phase.

The geometric comparator itself needs no board, consistency check,
period minimization, or historical enclosure. Obtaining this version's
input panel still uses the certified vertex seed. This is an identity
of predicates, not a measured runtime bound.

## Why no extra primitivity check is needed

The compressed circuit already gives a physical translating orbit,
a true first return in L-steps, and a periodic P-read spelling
(`graph_test`, `timed`, `actual`). It is not assumed beforehand that
P is the least physical period. For repeated read spellings,
`repeat_profile` shows that the second-lap geometric mask agrees
pointwise with the one from the primitive read root. Since |m| divides
P, a successful length-P comparison is equivalent to joint realization
of m and that root.

If Q is the least read period, such a joint realization forces Q=Lj for
some j>0. The actual trajectory also has period Q. By its first
graph return k, k divides j, while Q divides P. Hence P=Q
(`irreducible`). Literal-phase identification of the active vertex
then gives actual acceptance, not merely existence of some compatible
vertex. The converse follows from the previously verified stamp and
read-label theorem.

`replacement` and `occurs` retain the first-circuit premise explicitly.
A bare geometric match or a long walk is not an acceptance certificate.
