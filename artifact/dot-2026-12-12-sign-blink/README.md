# No temporary gain of a coincidence

Import `SignTraceBlink`, namespace `LangtonsAnt.SignTrace.Grid.Blink`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceGrid` and its dependencies. Eight local modules are
rebuilt in a fresh directory and their axiom audit compared. Verify files
with `sha256sum -c SHA256SUMS.txt`.

## The rule

Write q(t) for the site queried at t. For every i,j≥T inspect the
chain of bits [q(i+kP)=q(j+kP)], k=0,1,…. `NoPulse` excludes 0,1,0
as a **subsequence**, not just three successive entries. Equivalently,
every adjacent 0→1 on a chain must stay 1 forever on that **same**
chain (`gains`). A failure has an explicit witness with adjacent first
two bits and a later zero n≥1 shifts after the one (`Pulse`, `no_pulse`).
The pattern 1→0→1 is allowed; after that last gain it can never again
be lost (`permanent`).

For a fixed P, existence of such a T is equivalent to eventual forward
preservation, and also to eventual reverse preservation, of coincidences
(`forward_iff`, `reverse_iff`). The starts need not agree. These purely
geometric equivalences hold on every board. With finite active ink,
in particular with finite support, this is equivalent to existence of
a physical translating tail of period P (`translation_iff`). Consequently
on a finite board without such a period, pulses occur arbitrarily late
(`forever`). No universal stabilization is assumed or proved. P=0 is
tautological; the counting statements below require P>0.

## Losses versus gains

* Same-phase pairs can never gain: a permanent equality at positive
  separation divisible by P would trap the head. Thus every same-phase
  coincidence pulls back through all earlier common shifts (`pull`).
  If a site recurred, some phase would recur there. Choose two visits
  i,i+d at that phase. An arbitrarily late visit w of the same phase
  pulls back to a visit w−d. Pulling back this pair in turn forces
  all visits i+kd and traps the head (`impossible`, `transient`).
* A **loss** is equality at i<j and inequality after one P-shift. It
  pulls back as far as the first P query times starting at T. Let W
  bound the gap to every return from any of those P times. Such a W
  exists by transience (`width`); it depends on the orbit and T.
  A loss is determined by i mod P and gap j−i, a positive multiple
  of four at most W. There are at most P⌊W/4⌋ losses (`losses`).
  After their earlier endpoints the forward rule holds (`settle`).
* **Gains** are counted separately. Their permanent links survive
  into the forward tail. Two gains with equal ordered phase residues
  must be the very same pair: in that tail site and phase determine
  time, forcing both alignments, and a later gain would contradict the
  first one's permanence (`chain`, `gain_unique`). For d dividing 4
  and P the entire suffix has at most P(P/d−1) **ordered** gains
  (`ordered_gains`), e.g. 2600 for P=104 and d=4.
* `joint` gives the precise starts at or after T: pass the earlier
  endpoints of all losses, then of remaining unordered gains. The
  rosters are existential; the counts alone do not give an algorithm
  to recognize a last exception or a bound on its absolute time.
