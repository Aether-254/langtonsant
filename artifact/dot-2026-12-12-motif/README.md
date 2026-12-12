# A sub-doubling diagonal traffic envelope

For any consistent word of period P, displacement (m,−m) with m>0 and
layer span 2q, `LangtonsAnt.S120.Motif.period_half` proves

    P + 2m ≤ 4m ∑_{0≤k<q} E(k)
    E(0),...,E(4) = 1,3,6,10,19
    E(k+5) = 3 E(k+3) + 2 E(k) + 1.

The all-depth cut theorem is `flow_cap`; `envelope_rec` checks the
recurrence. The kernel also checks the rational majorant `period_growth`:

    P/m + q + 2 ≤ (48/5) ((11/6)^q − 1).

No real logarithms, divisions or floating-point claims are needed in the
formal statements. Here are exact upper coefficients for P/m, not claims
of attainment or of uniqueness:

| span | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| bound | 78 | 154 | 286 | 542 | 990 | 1842 | 3342 | 6166 | 11182 |

This improves the general square-incidence bound. More specialized
arguments may still be stronger at small widths. Nothing here assumes
that an arbitrary finite seed enters a strip, or proves that it does.

## The certificate

* Project each move to a sign: + moves farther from the selected wall,
  − moves closer. The signs and an initial arrival heading determine the
  reads and the entire physical walk. For a physical first return, the
  stable ranks at the endpoints differ by one, even across a period seam.
  Thus a proposed sequence that forces identical reads at those endpoints
  is impossible. `MotifReturn` and `MotifHistory` verify this test for
  arbitrary nonempty return segments.
* A 13-sign recent history is mapped to one of 25 potential indices by
  a binary trie. For each transition, u is the incoming sign and v is
  the outgoing sign. `MotifVerifier` explores both values of every
  unresolved bit until both labels are known. A branch must either pass
  the potential test or have a forbidden prefix of length 6, 10 or 14
  (respectively a return of length 4, 8 or 12 plus both endpoint signs).
  `table_checked` in `MotifTable` discharges the complete tree by
  `decide +kernel`. There is no assumption that the list of forbidden
  motifs is exhaustive or that accepted paths are realizable.
* Fix a target cut at depth k. Let d=k−depth, positive toward the wall.
  Define a(0..4)=1,3,5,7,13 and a(n+5)=3a(n+3)+2a(n). At a phase with
  d≥0 the income is +a(d) if u≠v and −a(d) otherwise. Deeper phases
  have zero income and zero potential. The account inequality is

      current potential + inward crossing at d=0
          ≤ income + next potential.

  For every accepted transition the table checks d=0..7 and the entry
  condition from d=−1. Each potential satisfies
  φ(d+5)=3φ(d+3)+2φ(d)+2 for d≥2. Hence the local inequality for
  d≥8 follows by positive linear combination of earlier inequalities:
  the two additive constants cancel. This is the purpose of
  `holds_all` in `MotifPotential` and `step` in `MotifStep`.
* Summing around the word cancels all potentials. The stable-rank
  black/white inequalities bound the net income at depth j by
  m a(k−j) for even j and 0 for odd j. Thus the inward flow is at most
  m E(k), with E(k)=a(k)+a(k−2)+... . Opposite cuts have equal traffic.
  Exactly one depth of each reflected pair is odd; counting east
  departures on those cuts yields the claimed period bound.

## Reproduction

Run `bash artifact/dot-2026-12-12-motif/check.sh` with Lean 4.36.0.
It builds only `+DiagonalMultipleLanes` in the main project, then checks
S120, S121, S122, the required incidence modules and all files here from
source in a temporary directory. It compares the axiom report against
`axioms.txt`. All reported dependencies are subsets of propext,
Classical.choice and Quot.sound.

Optional: run `python3 rebuild.py` here. Using only the standard library,
it reconstructs a longest-suffix automaton for 14 candidate motifs and a
finite Bellman relaxation yielding the seed potential vectors. It compares
the resulting trie and 25 seed rows against the Lean files. Neither that
exploratory computation, its chosen horizon nor the proposed 14 motifs
are trusted by Lean. Run `sha256sum -c SHA256SUMS.txt` to verify the files.
