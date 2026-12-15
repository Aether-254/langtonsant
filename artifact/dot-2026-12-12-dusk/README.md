# A wider *conditional* reduction for compressed wall charges

`LangtonsAnt.RankPorts.TwinWall.projected_charge` extends the existing
probe interface. Let d be a positive number of cuts no larger than the
word span, and let C ≤ min(41,d+30). If the corresponding finite
probe is verified, then every consistent word of drift (2,−2) has
inward crossing charge greater than C on that side. No upper bound on
the physical period is used. At the 132-tick horizon the centered
difference bounds allow 82 retained phases. The odd-row reserve on
the first d−1 cuts bounds the duration spent projecting the last cut.

The numerical input **`deeper.work.good` is not proved here**. It
asks for a kernel rejection of a nine-cut bottom prefix of charge at
most 39. Assuming that input:

* `forty_of_check` yields lower nine charge at least 40.
* `seven_of_deeper` leaves at most P/2−40 for the top seven cuts at
  width W ≥ 16 (at most 28 for P = 136).
* `wide_of_deeper` gives 4W + 72 ≤ P and 16W + 128 ≤ 3P at W ≥ 18.
* `short_of_deeper` gives W ≤ 16 when P < 144.

The weaker unconditional lower nine bound of 37 in `TwinCuts`
continues to stand independently.

## Replay

With Lean 4.36.0 and the compiled dependencies listed in `check.sh`
on LEAN_PATH, `bash check.sh --direct` builds these symbolic
implications in a fresh directory and audits the public proof axioms.
The optional `python3 -B explore_dusk.py` uses the Lean interpreter
to repeat a preflight on the same numerical query (3,249 nonterminal
prefixes, 5,703 matrix checks). Its trace digest is checked for
reproducibility, not substituted for a kernel proof.
