# Exact discovery-price existence on 3q ≤ 5p

Import `SnowWeave`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Weave`. Let V be the
number of distinct sites queried during [0,N). For natural
p,q,a, ask whether some natural C bounds

    q V ≤ p N + a B + C

for every finite initial state with B distinct initial marks
and every N. The same answer holds on arbitrary boards if
B need only cover the initially black sites queried in [0,N).

## Criterion

For 3q ≤ 5p, `exists_iff`, `active_iff` and `decision` give
the exact arithmetic test, with no search for C or for a walk:

* q ≤ p: yes, with C=0;
* q > p and 11p ≤ 7q: exactly when 6q ≤ 8p+a;
* q > p and 7q < 11p: exactly when **both** 6q < 8p+a
  and 2(q−p) < a.

The train inequality changes from weak to strict immediately
above p/q=7/11. At p=7k,q=11k the criterion is 10k ≤ a,
including k=0. Neither rational division nor a positivity
assumption on q is required by the Lean statements.

## Interpolation

For u=q−p>0 in the upper branch, put x=max(2u−p,0) and
d=u−4x. Then u=4x+d, 7x+2d ≤ p and 10x+2d+1 ≤ a.
Write R=N−V. Add x copies of the rail inequality
4V ≤ 7R+10B+23 to one geometric inequality
dV ≤ 2dR+(2d+1)B+204d²+8d+5. This proves sufficiency with
C=23x+204d²+8d+5, not asserted least. The strict obstructions
are independent: ratcheted rails for the train constraint,
all-fresh spirals for the other. The lower branch reuses the
closed Glaze theorem.

Run `bash check.sh` for a strict replay and axiom audit.
