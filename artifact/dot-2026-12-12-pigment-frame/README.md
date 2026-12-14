# Headless classification on an eighteen-cell black frame

Import `FrameVerified`, namespace `LangtonsAnt.Pigment.Frame.Verified`.
The executable flag `seek` sees only the outermost eighteen rows or
columns on each side of the current black bounding rectangle, not
its interior or the ant's head or direction. For each finite-support
orbit the flag eventually agrees with eventual standard translation,
including on any exact listing of the displayed frame. There is no
finite negative test or supplied bound on the settling time.

* `positive` requires a genuine later frame of the given orbit; the
  displayed extent must bound twice the radius of the starting head
  and black support.
* `common` says two finite-support orbits with equal displayed frames
  at cofinally late observations share eventual standardness. Their
  times, heads, and undisplayed interiors need not agree.
* `bounded` gives a separate exact existential criterion: a suitable
  rotated later observation supplies a list of at most 275 black
  entries in a 25-by-11 diagonal tile. The `Patch` premise requires
  the shown entries to be genuine and forbids omitted black cells in
  the two specified active slabs. The initial-radius bound and
  positive `sight` test still apply. This is **not** a guarantee for
  arbitrary subsets of 275 black cells or for arbitrary cropped data.

The explicit cycle bound checks all 104 standard phases with ordinary
kernel reduction. Other modules transport the geometric frontier
constraints and the sparse snapshot argument. There is no new
large control table or claim of universal translation.

Replay with Lean 4.36.0:
`bash check.sh "$prior_olean_paths"`, providing compiled
`PigmentBoard`, `PaletteVerified`, `TwoCellDiagonalExtremal` and
their prerequisites on the absolute search path.
