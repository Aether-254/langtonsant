# Physical read-language bounds for black cache events

Entry point `import SuffixLexicon`, namespace
`LangtonsAnt.BlackCountBound.Lexicon`. Use Lean 4.36.0 with
the release `BlackCountBound2`, the CALYX `CalyxTree`, and
their prerequisites compiled on an absolute colon-separated
LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

## What is counted

Fix W>0, a≥W, and any starting board, including an infinite one.
The interval is **n transitions** [a,a+n). Its **n+1 snapshots**
include both endpoints a and a+n. At snapshot t the key is the
length-W read suffix at times [t−W,t). There are no extra heading,
position, or cache bits.

* M = `missCount s W a n` counts only black queries not found
  among sites read in the preceding W steps.
* E = `evictionCount s W a n` counts only black evictions.
* `mark s W a n` is M+E as a natural number (`events`). Both
  counters refer to the same half-open transition interval.
  This is **not** a lower bound on M alone or E alone.

## Dictionary theorem

For any list D covering those n+1 keys, even chosen retrospectively,

    n+1 ≤ (M+E+1) |D|,        floor(n/|D|) ≤ M+E.

See `tally` and `dictionary`. Stamp each key with the cumulative
black-event count strictly before its snapshot. Equal stamps mean
all intervening transitions are event-free. Equal keys across such
a nonempty segment are impossible by the release finite-cache
no-return theorem. This injects the snapshots into D times the
possible stamps 0,…,M+E.

Three useful choices of denominator:

1. `local_bound` uses the number of distinct suffixes in this
   particular interval (`seen`). It is the smallest covering
   dictionary size, not necessarily the sharp event denominator.
2. `event_bound` uses **L(W)=length(Prism.tree W)**, the exact
   size of the physical read language over all boards. Each key
   is realized by the ant state at t−W (`repr`, `physical`).
   In particular every L(W)-transition block contains a black
   event (`event_in_block`). Always L(W)≤2^W, and for W≥5
   already 8L(W)≤7·2^W by the forbidden square returns and
   CALYX submultiplicativity.
3. CALYX gives 10^W·L(W)≤14·17^W. Thus `geometric_bound` can
   use **floor(14·17^W/10^W)** without evaluating the read
   tree. This is an upper bound on L(W), not the exact size.
   It is strictly smaller than 2^W for W≥17.

A smaller denominator does not imply a strictly larger rounded
quotient at every n.

## Signed and finite-support forms

Let Δ be the change in live black cache size, and G the signed
right-minus-left read balance in [a,a+n). On any board,
G−Δ=E−M (`flux`). Thus for K=floor(n/|D|),

    K+Δ ≤ G+2M,        K+G ≤ Δ+2E.

See `signed` and `signed_global`. If the two endpoint suffixes
agree then Δ=0. If also G=0 then M and E are equal, each at least
half the language quotient (`balanced_repeat`).

On a finite-support board let B₀ and B₁ be the black populations
at a and a+n. The exact live-cache version gives

    B₀ + Δ + K − 2M ≤ B₁

(`board` for arbitrary covering D; `finite` for L(W)).
Specializing a=W, n=N−W, Δ≥−W gives the release C2 form
with denominator L(W) in place of 2^W (`finite_prefix`).
The endpoint lists must enumerate the entire black sets without
duplicates. No periodicity or eventual highway hypothesis is used.
