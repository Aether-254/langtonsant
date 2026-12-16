# Recovering the ordered cycle label from compressed transcripts

Entry point `import WeaveStamp`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Weave`.
Replay with `bash check.sh PATH` providing **ImprintCheck** and its
dependencies. No numerical graph is run.

Let p = half |m|, a = fee m, L = 2p and M = window p a. A compressed
graph vertex records a filtered M-read transcript. At each position
of an infinite path (accepted or not), decoding that transcript agrees
with the actual M consecutive reads starting at the corresponding
physical launch (`slice_eq`). This uses the canonical overlap and
physical gluing proofs from Track and Spindle.

## Why a transcript covers at least nine strides

`charge_finite` compares the forced horizontal gain after 616 posts
with the verified 42-step growth bound and its additive 615. It yields
21a ≤ p. `charge` needs no support assumption on the input rail:
the existing rail-to-path theorem supplies a finite reference seed
with the same p and a. Consequently gaps p a ≥ 10 and
M = 2(p−a)·gaps p a ≥ 9L. The geometric rate is used only on
genuine rails, not on arbitrarily proposed parameters.

## Exact concatenation

Take a certified first circuit of k edges from z and the ordered list
xs of its k source indices, with no closing duplicate. Put P=Lk.

* `gather` takes L reads from each decoded vertex, obtaining precisely
  the initial P-read panel of the physical seed.
* Alternatively set d = floor(M/L), the largest whole stride spacing
  permitted by the transcript length. `maximum` gives d≥9. `select`
  takes the indices at positions 0,d,2d,... strictly below k. It chooses
  exactly ceil(k/d) ≤ ceil(k/9) vertices. `gatherAt` concatenates their
  first dL reads and trims to P. The possibly overhanging last slice is
  legitimate by path continuation and contributes only its required
  prefix. `panel_eq` verifies both constructions.
* `ordered` rotates this P-bit panel by the exact
  stampAt = P+(L−anchor m−1). The result is the original ordered label,
  of length P (`label_eq`).
* `emit` applies the Imprint geometric comparator, with no physical
  board simulation after the ordered indices are available. `fallback`
  gives equality to Imprint's first-panel implementation. For the
  normalized m=shrink l, `terminal`, `reject` and `stamp` preserve the
  historical predicate on all certified circuits, including failures.

The sampling bound concerns transcript decodes once the complete cycle
indices are known. It does not reduce the number of edges that must be
certified, and is not a runtime estimate. The explicit `chain` utility
can obtain the indices by following edges, but a long list by itself
is not a valid circuit certificate.
