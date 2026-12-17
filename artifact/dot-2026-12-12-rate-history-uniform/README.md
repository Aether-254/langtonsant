# Uniform recurrence plus vanishing mismatch already gives exact periodicity

Import `RepriseAtlas` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise`).
Replay with `bash check.sh PATH` supplying **RepriseTail**,
**NoisySparse**, **WheelStandard** and dependencies. No simulation
or search is performed. `RepriseCriterion` does not need the
standard specialization.

For an arbitrary infinite Boolean target w, assume **no period**.

* Uniform means that for every n, some L>0 makes every length-L
  target interval contain a complete occurrence of the initial
  n-symbol prefix.
* Near means that for every c,N there exist n≥N, start t and
  initial observer p with c·Hamming(w[0:n],observed[t:t+n]) < n.
  The observer and start can vary with both c and N; neither
  ink containment nor a padding bound is required.
* On a finite-support trajectory, `member_iff` proves that Uniform
  and Near together are **equivalent** to periodicity of w and
  exact varying-observer matching of every finite prefix. For any
  such w with a mark, `physical` also forces physical translation.
  The all-zero target alone does not force this.
* `member_translating` needs only a translating tail in place of
  finite support. `standard_iff` identifies the same 313 atlas
  words for a standard highway. Every nonzero one has least
  period 104, not necessarily a single fixed-observer realization.

The proof separates two issues. `missed` says that if a prefix
recurring in every L-window were impossible, every observer on
every n≥L comparison would make at least n/(2L) mistakes. This
extracts exact prefixes from sparse errors for uniformly recurrent
targets. `thin_limit` says that without physical translation, every
exact limit has vanishing upper Banach mark density; uniform
recurrence with a mark contradicts that conclusion. On a translating
orbit the earlier RepriseTail result restores the physical period
from index zero using just arbitrarily late prefix returns.
