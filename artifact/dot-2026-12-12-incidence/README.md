# All-depth square incidence and the diagonal period envelope

For a consistent cyclic word of period P, displacement (m,−m), m>0, and
layer span 2q, the Lean theorem `LangtonsAnt.S120.Incidence.period_half`
gives

    P + 2m ≤ 4m ∑_{0≤k<q} R(k)
    R(0),R(1),R(2) = 1,3,6
    R(k+3) = 2 R(k+2) + R(k) + [k even].

Thus R begins 1,3,6,14,31,69,152,336,741. The following coefficients
bound P/m (not claims of attainability):

| span | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| cap | 94 | 218 | 494 | 1102 | 2446 | 5410 | 11950 |

This estimate applies to all half-spans, not just the displayed cases.
`period_growth` proves the integral form of

    P/m + 2 ≤ (272/41) ((75/34)^q − 1).

It improves the **asymptotic base** of the S121 threefold propagation;
other small-span or fresh-site arguments can be stronger for specific
widths. It is not a classification, a lower bound on m, or a claim that
arbitrary trajectories enter some finite strip.

## Why the recurrence works

1. Orient the layer coordinate so the chosen wall is its minimum. A
   reversal from decreasing to increasing is called an apex; the opposite
   reversal is a valley. At an isolated reversal (neither adjacent phase
   reverses), the three central read bits coincide. The four moves form
   a square. The exact first-return rank law makes the endpoint colours
   opposite, so exactly one endpoint at distance two reverses. This
   works across the phase seam and at every layer, including even ones.
2. Fix k. Each apex at depth ≤k is charged to adjacent reversing phases,
   or to reversing phases two steps away across a straight phase. Every
   apex issues at least one charge. Every recipient is a valley at depth
   ≤k+2 and accepts at most one charge per side. A valley at k+2 can
   accept only long charges; two would contradict the isolated-reversal
   law applied at the recipient itself.
3. Write F(k) for one-way inward traffic, Y(k) for the number of valleys
   right at depth k and D(k) for their cumulative count through k. The
   excess of apices through k over valleys through k is exactly F(k).
   Thus the two-sided charge count yields

       F(k) ≤ D(k) + 2 Y(k+1) + Y(k+2).

   Every valley consumes two outer-facing ports. Combining this with the
   stable-rank black/white inequalities gives

       F(k+1) + 4 Y(k+1) ≤ 3 F(k) + [k odd] m.

4. The reserve 4D(k)+2F(k)+F(k+1)+(1+[k odd])m controls F(k+2).
   Its one-step growth is at most F(k)+F(k+2)+[k even]m. Induction yields
   the stated recurrence. Opposite cuts have equal traffic, and east
   departures occur only at odd depth. Taking exactly one cut from each
   reflected pair bounds the east count by the half-sum; S121 identifies
   four times that count with P+2m.

## Reproduce

Run `bash artifact/dot-2026-12-12-incidence/check.sh` from the repository
with Lean 4.36.0. The script builds only `+DiagonalMultipleLanes` and
checks S120, S121, S122 and these modules from sources in a fresh temporary
directory. It compares the public declarations' axiom reports with
`axioms.txt`; all are subsets of propext, Classical.choice and Quot.sound.
The numerical span specializations use kernel evaluation. No external
search results, axioms or native reduction are assumed.

For file integrity, run `sha256sum -c SHA256SUMS.txt` in this directory.
