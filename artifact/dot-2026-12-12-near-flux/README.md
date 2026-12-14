# Moving oblique strips: a lower density on distinct queried sites

Namespace `LangtonsAnt.NearAxis.Flux`. The set at prefix n consists of
positions queried at times 0,…,n−1, **each counted once**. Fix a nonzero
integer normal (a,b), and use

    A = max(|a|,|b|),  B = min(|a|,|b|),  g = gcd(2A,A+B),
    E = max(11A−19B,10A−10B,9A−6B) − g,
    P = 11(19+2A/g).

The symbols `major`, `minor`, `NearAxis.envelope`, and `price` give A, B,
E, and P. No coprimality hypothesis is needed. Let S = `rangeSize s n`,
K = length of `exterior a b L U s n` and M = length of `ink a b L U s n`.
K counts distinct queried cells outside L ≤ ax+by ≤ U. M counts distinct
queried cells **inside** the strip that were initially black. The two
sets are disjoint. Neither unqueried ink nor elapsed time is charged.

For **any** board and every prefix, `adaptive_bound` proves

    U−L < E    ⇒    S ≤ P(K+M+2) + 33 + K.

The strip may be picked after seeing the prefix. `arbitrary_cover` allows
covers of the two sets instead of their exact lists. On finite-support
boards, `support_density` gives the following quantifier order:

    ∀ r,d : Nat, ∃ N, ∀ n ≥ N, ∀ a,b,L,U : Int,
      0 < A → U−L < E → (P+1)r < d → r S ≤ d K.

In particular for a fixed normal every rational fraction strictly below
1/(P+1) eventually works uniformly in the offsets. Even the normal can
vary if it meets the price condition. `divergence` gives uniform
divergence for bounded P. `robust_density` needs no board hypothesis if
K is replaced by K+M; `density_of_bounded_ink` only assumes a common
bound on the relevant M values. These are **not** bounds on the fraction
of time outside a strip, nor do they imply permanent exit.

## Proof outline

1. On a parity class a fixed level repeats vertically after 2A/g rows:
   a simultaneous horizontal shift preserves both parity and level.
   Thus a correctly aligned slab can start within 2A/g−1 rows of any
   proposed launch. This gives a quantitative version of the near-axis
   placement, not just an arbitrarily distant launch.
2. Apply the same 8-, 9-, or 10-column aligned white barrier that yields
   the envelope. If the path crosses the relevant slab, an exterior
   query or initially black query must occur there. Replacing unqueried
   cells by white is justified by query replay.
3. Disjoint blocks of 19+2A/g rows can each charge a different row. Split
   the paid rows strictly above and below the start, and count them
   jointly. The full row range is covered by (19+2A/g)(K+M+2)+3 rows.
   Since U−L < 11A, at most eleven interior cells occur per row. Rotate
   by a quarter-turn or negate the normal if needed.
4. The queried support grows without bound. Absorb the additive cost
   uniformly: for positive r the admissibility condition forces P ≤ d.

## Replay

Use Lean 4.36.0 and an absolute colon-separated prerequisite path
containing `NearEnvelope`, `SiteRatio` and all transitive dependencies.
No new certificate computation is required.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks the six modules with warnings fatal and compares 19
public theorem axiom reports with `axioms.txt`.
