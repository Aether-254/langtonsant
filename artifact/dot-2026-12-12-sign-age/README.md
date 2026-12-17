# Fixed-length blocks with arbitrarily old predecessors

Import `SignTraceAge`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Age`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceHunt`, `SignTraceBridge` and their
dependencies. The five modules are rebuilt and their audit is compared.
Verify with `sha256sum -c SHA256SUMS.txt`.

## Hypotheses and equivalent obstructions

Assume a source with finite **active** black supply (finite board
suffices), a positive P, and Stable P, i.e. each fixed horizon of the
moving reset metric eventually repeats under shift P, possibly with
its own cutoff. Then these four conditions are equivalent:

1. Every actual read limit has infinite active supply (`Unlimited`).
2. Some D>0 satisfies `FrequentOld`. For every predecessor cutoff T and
   age target A, every sufficiently late n admits a consecutive pair of
   visits i,j to a common site with
   `T ≤ i`, `i+A < n < j < n+D`. The read is white at i and black
   at j. The phase of i is a sink and that of j a source of the
   persistent return graph. A shift-split of this pair is not required.
3. Some D>0 works for **every** actual limit z: every open block
   (a,a+D) in z contains the first query of a black site (`Dense`).
   First means relative to the beginning of z, not reset at a.
4. Some D>0 works for every k: every sufficiently late [t,t+kD)
   queries at least k distinct sites that are black at t (`Rate`).
   The source cutoff may depend on k. Equivalently, the first kD
   queries of every actual limit reveal at least k initially black
   sites, simultaneously for all k.

The same D can witness all conclusions (`bundle`). It may depend on
the source and period. There is no source-independent number here.
In particular, this is not a density assertion for globally first
black reads of the original finite source.

## Proof and the role of finite supply

The fixed persistent graph has a width W bounding all persistent
return gaps. The uniform lookahead theorem supplies a black discovery
outside radius W within one fixed D. Finite initial active supply
gives a previous visit after any fixed cutoff at every late enough
cut, by the first-use deadline of the source **at that cutoff**.
The linked black site therefore lies in a white-to-black bracket
of length >W. The stable desert excludes every gap in (W,A+D]
eventually, forcing the predecessor to precede n by more than A.
The discovery remains within D because D was fixed before A.
`blocks` retains more than k distinct witnesses outside adaptive
forbidden patches and moving squares, with D depending also on these
fixed parameters.

For a limit block starting at offset a, choose A=a before taking a
late approximation. The predecessor predates the whole approximation,
so the black query is genuinely fresh in that limit. Distinct blocks
give distinct sites. Bounded-prefix transfer gives the claimed source
windows with separate cutoffs.

## Application to the classified 104 case

No period classifier is imported in this generic packet. With the
separately audited `SignTraceCap`, the specialization is:

```lean
import SignTraceCap
import SignTraceAge
namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral.Active

example {s : State} (hf : FiniteSupport s.board) (h : Stable s 104)
    (hn : ¬EventuallyStandard s) :
    ∃ D, 0<D ∧ Age.FrequentOld s 104 D :=
  Age.fixed (Supply.of_finite hf) h (by omega)
    (fun _ hz => Capped.infinite h hn hz)

end LangtonsAnt.SignTrace.Grid.Local.Limit
```

No universal stabilization or nonstandard example is claimed.
