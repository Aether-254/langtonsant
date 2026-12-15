# A finite-prefix meter for the static one-bit signal

Import `RippleLanguage` (namespace `LangtonsAnt.Ripple`). This extends
the static paint in Ripple, with no hypothesis of periodicity, no
enumeration of boards and no observed pose or color. The detector
reads only the painted bit string at the ant's positions.

## Exact test

For N=n+2 observed bits x, each possible conserved key k predicts n
interior turns `w(i) = x(i) XOR x(i+2) XOR k`. Put the first interior
pose at (0,0), north. The predecessor was (0,-1). Follow the turn word;
at each site's first occurrence, charge one if the read there was
black, **except at the predecessor**, where one is charged for a white
first read. Its color had been toggled at time zero. A predecessor
never reached again costs nothing: either initial color permits a
suitable initial heading.

* `split_bill`: the two hypotheses mirror all visited positions. Their
  costs sum exactly to the number of distinct interior query sites.
* `build` uses the charged cells as the entire initial black set. Eight
  translations suffice for all choices of k and the two initial bits.
  `check` tests this one seed, not a search over hidden boards.
* `minimal`: there is a board initially supported on at most m black
  cells with key k and those N observations iff the test passes and the
  adjusted invoice is at most m. In particular the invoice is the
  attained minimum. Check success is independent of k. An input is
  ambiguous at budget m iff the check succeeds and both bills fit.
* `identify bits m : Option Bool` returns the sole feasible key, or
  `none` for ambiguity or impossible input. `accepts` tests individual
  hypotheses. `identify_sample`, `stop_iff` and `optimal` verify the
  executable interface, including that no shorter test can soundly
  certify an answer on an ambiguous prefix. Zero, one and two bits
  never suffice, even for a blank initial board. Three all-false bits
  on that board determine the key as false; false, false, true
  determine it as true.

## Infinite sequences and limits

* `language_iff`: an infinite binary sequence is a signal of some
  initial board iff every finite prefix passes. Both keys are then
  possible with unrestricted boards. This uses a single union of
  invoices, not a different board at each time.
* `finite_exact`: a signal with a specified key and initial budget m
  exists iff all prefixes pass and that key's costs never exceed m.
  Its invoices stabilize, so one finite seed realizes the whole trace.
* `predict bits : Bool` picks the cheaper key (false on ties).
  `eventually_key` and `predict_sample` show convergence on every
  finite-board signal without a support bound. The wrong cost grows
  beyond every constant. Once the key is right the difference formula
  decodes every interior read; the very first read is not included.
  With a known budget m the sound `identify` test eventually returns
  the key permanently (`stops`).
* `counterfeit` and `no_neighborhood`: with **no prior budget**, every
  actual prefix can be imitated on another finite board with opposite
  key. No finite stopping certificate can always determine it, even
  locally at a specific finite-board signal. This is consistent with
  convergence and full-trace uniqueness; the imitator depends on N.

## Replay

Lean 4.36.0. Supply `RippleComplement`, `RippleTail`, `PeriodicWord`
and their dependencies in LEAN_PATH. Run `bash check.sh --direct`.
All definitions tested by `identify` and `predict` are executable;
the unrestricted limit construction is a classical proof, not an
algorithm for deciding from an infinite input.
