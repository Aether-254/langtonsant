# Optimal noisy-target prices for translating trajectories

Import `NoisyJoint` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Noisy`). Replay
with `bash check.sh PATH` supplying **NoisyBlocks**, **CostUpper**
and their dependencies.

Fix an initial four-front baseline z and two arbitrary natural
weights a.pad and a.err (including zero). The price for thresholds
p and n departures t,...,t+n−1 is

    a.pad * gap(p,z) + a.err * Hamming(observed[t:t+n], target[0:n]).

Here gap is raw L1 front distance at initialization, not distance
between the boxes at t. For a positive joint period P of the target
w and physical trajectory, and physical displacement v over P, form

    quote(u) = a.pad * (|v|₁ − marks(u,P)) + a.err * Hamming(w,u; P).

Candidates u range over the periodic varying-observer limits
(`Wheel.Member`), including silence. They have period P and at most
|v|₁ marks per block. **The minimum quote is the sharp additive-
constant rate per P departures.** Concretely `best_price` proves
both of the following are equivalent to minimum ≤ r:

* Budget: there is a constant K such that for each k one can choose
  t,p independently with price at kP departures ≤ kr+K;
* Outer: for each desired delay A one can choose a single t≥A and K,
  then for each k choose p enclosing z with price ≤ kr+K.

No bound, containment or startup restriction applies to Budget.
Outer preserves legitimacy when z initially encloses the head and
ink. The finite optimizer `best` uses an exact catalogue as input,
and `best_witness` realizes its **chosen stream** on every tested
length at a common start. It gives exact error k times the Hamming
term and exact gap k times the missing mass plus the fixed advance
of z by t. No equality test between infinite streams is needed.

For the lower bound, `uniform` gives one startup allowance M
independent of target, weights, observer or start. Every price on
k blocks is ≥ kd−(M+2)d for any lower bound d on quotes. After the
common startup, `late` loses only 2d, accounting for the two possible
parity switches. Gap is charged **once** using disjoint discrepancies
against z, rather than reused for each stable block.

For an arbitrary q-periodic target and positive physical period P,
`joint` uses the joint block Pq, physical displacement qv and only
the original 1+3P candidates from any sufficiently late fixed-box
sample. Each padding term is scaled by q; Hamming is measured on
Pq departures. Periods need not be minimal. This is a conditional
optimizer, not a decision procedure for translation or for finding
the required late threshold; no numerical search is run.
