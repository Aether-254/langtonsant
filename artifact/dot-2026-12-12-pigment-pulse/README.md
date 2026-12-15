# A headless phase pulse on seven outer layers

Import `SealPulse`; namespace `LangtonsAnt.Pigment.Seal`. For every
finite-support initial state, `pulses` proves there are a cutoff and
a residue modulo 104 such that, at every later time, the executable
`pulse` is true **iff the orbit is eventually standard and the time
has that residue**. The input is a list of black coordinates, not
the head, direction or time. This is one pulse per 104 updates on a
standard tail, not a status signal at every update.

* `Shell 7` requires a genuine display of all black cells in the
  seven outer rows or columns on each side of the current black
  bounding rectangle. Extra genuine black cells, arbitrary order
  and repetitions are permitted. `trimmed` applies this to the
  executable `border 7` of any exact black list.
* `pulse_positive` needs a display at an actual time of the given
  orbit and `Fits`: twice the initial infinity-norm radius of the
  head and black support is at most the displayed infinity-norm
  extent. `witness` gives the corresponding existential equivalence.
  There is no effective cutoff here, no finite negative test and no
  claim that every orbit translates.
## Replay

Use Lean 4.36.0. Prebuild the modules from the sibling
[pigment seal](../dot-2026-12-12-pigment-seal/) and `FrameRim` from the
sibling [pigment frame](../dot-2026-12-12-pigment-frame/) with their
transitive dependencies. Pass the absolute, colon-separated paths to
those oleans to `bash check.sh "$prior_olean_paths"`. The checker builds
the five new modules in order in a fresh directory and checks every
printed axiom against the audited output. No native oracle is used.
