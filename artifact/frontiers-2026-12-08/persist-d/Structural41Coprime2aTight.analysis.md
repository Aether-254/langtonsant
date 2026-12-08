# R41: universal coprime 2a lower bound

## Result

The requested lower bound is proved for every coprime pair with
`2 <= b` and `2*b < a`. There are no excluded residue classes and no
additional assumptions beyond the original consistent-word interface.
This is a lower-bound result; it does not assert existence of a word
attaining width `2*a` for every pair.

The new module imports R40 without modifying it. All seven theorems were
checked with the requested Lean path, memory limit, and warning policy.
There are no proof holes, introduced axioms, or native evaluation leaves.

## Direction-sensitive construction

For horizontal states let `t=L-a` in direction E and `t=L` in direction W.
At depth `2*a-1`, both satisfy `0 <= t <= a-1`. A short two-step edge
changes t by +/-b and flips direction. Thus its conserved label is

    r(E,t) = t mod (2*b)
    r(W,t) = (t+b) mod (2*b).

Reducing only modulo b loses this direction information.

Put `d=a-b`, `g=gcd(d,2*b)`. Coprimality implies g divides 2, so g=1 or
g=2. Write `d=g*v` and `2*b=g*m`, and choose Bezout coefficients satisfying
`v*k+m*j=1`. Define the integer scalar function

    F(r) = -((-k * floor((r-b)/g)) mod m).

Three facts are proved in `lifted_potential_exists`:

    F(r+2*b) = F(r)
    F(r+d) = F(r)+1                  for 0 <= r <= b-1
    F(r+d) <= F(r)+1                 for every integer r.

For the middle fact, the quotient q=floor((r-b)/g) satisfies -m<q<0.
The Bezout relation shows (-k*q) mod m cannot vanish. Translation by d
decreases the modular rank by one, without wrapping on this interval.
The global inequality allows the wrap elsewhere.

The extension to all four directions is

    X(L,E) = F(L-a)
    X(L,W) = F(L+b)-1
    X(L,N) = if a+b <= L then F(L-b-a) else F(L)-1
    X(L,S) = if a-b <= L then F(L+b-a) else F(L)-1.

The successor-closed state predicate S records the level window and valid
predecessor horizontal positions. Every legal successor satisfies

    X(successor) >= X(current) + horizontal_displacement.

This is an inequality, not a globally exact displacement potential.
In particular the W-to-N-to-W long edges require only the global weak
inequality. The initial exploratory formula check omitted these edges;
the final probe explicitly checks every legal one-step edge for S.

Telescoping around a periodic level-and-heading trace gives horizontal
drift <=0. The requested drift has first coordinate b>=2, a contradiction.
The inherited top-east phase lemma transfers this to the original word
statement, without weakening its hypotheses.

This also explains the absence of nonzero-drift directed cycles at the
mathematical graph level: the inequality excludes positive horizontal
drift. Reflecting L to (2*a-1)-L and reversing all headings preserves legal
states and edges, so it excludes negative drift as well. Level conservation
then excludes vertical drift. The reflection argument is explanatory;
the Lean theorem directly proves the needed positive-drift contradiction.

## Checked theorem interfaces

Namespace: `LangtonsAnt.Structural41Coprime2aTight`.

```lean
theorem no_drift_of_depth {a b : Int} {P : Nat} {w : Nat → Bool}
    {M : Int} {n0 : Nat} (hb : 2 ≤ b) (h2 : 2*b < a)
    (hg : Int.gcd a b = 1)
    (hper : wordTrace w (n0+P) =
      (addPoint (b,-a) (wordPos w n0), (wordTrace w n0).2))
    (hdir0 : (wordTrace w n0).2 = .east)
    (hlev0 : lvl a b (wordPos w n0) = M)
    (hmax : ∀ m, lvl a b (wordPos w m) ≤ M)
    (hmin : ∀ m, M-(2*a-1) ≤ lvl a b (wordPos w m)) : False

theorem coprime_depth_bound {a b : Int} {P : Nat} {w : Nat → Bool}
    (hb : 2 ≤ b) (h2 : 2*b < a) (hg : Int.gcd a b = 1)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b,-a))
    {M : Int} (hMex : ∃ i, i < P ∧ lvl a b (wordPos w i) = M)
    (hmaxP : ∀ j, j < P → lvl a b (wordPos w j) ≤ M)
    {H : Int} (hH : ∀ m, M-H ≤ lvl a b (wordPos (repeatWord P w) m)) :
    2*a ≤ H
```

## Experiment

Run `python structural41_probe.py`. Final exit code: 0.

- 3,280 coprime pairs with 5 <= a <= 150, 2 <= b, 2*b < a.
- 2,484,976 legal one-step potential inequalities checked, zero failures.
- BFS coordinate consistency checked on every reachable edge, zero failures.
- Every pair has a missing reachable east long-edge origin modulo b.
- `(a+b-1,E)` is unreachable from `(2*a-1,E)` in every tested pair.

The last two observations are finite experimental results, not universal
reachability theorems in this module. The universal proof avoids needing
them. Python results are not imported into Lean.

## Build

```powershell
$env:LEAN_PATH='D:/langtonsant/.lake/build/lib/lean;D:/langtonsant/scratch-codex/persist-d;D:/langtonsant/scratch-codex/persist-d/olean29;D:/langtonsant/scratch-codex/persist-d/olean30;D:/langtonsant/scratch-codex/persist-d/olean31;D:/langtonsant/scratch-codex/persist-d/olean32;D:/langtonsant/scratch-codex/persist-d/olean33;D:/langtonsant/scratch-codex/persist-d/olean34;D:/langtonsant/scratch-codex/persist-d/olean35a3b'
lean.exe -M1536 -DwarningAsError=true -o Structural41Coprime2aTight.olean Structural41Coprime2aTight.lean
```

Compile exit code: 0. Full output is saved in
`Structural41Coprime2aTight.compile.log`. Exact dependencies:

    doubled_gcd:             [propext, Quot.sound]
    rank_nonzero:            [propext, Quot.sound]
    lifted_potential_exists: [propext, Classical.choice, Quot.sound]
    closure:                [propext, Quot.sound]
    recurrence:             [propext, Classical.choice, Quot.sound]
    no_drift_of_depth:       [propext, Classical.choice, Quot.sound]
    coprime_depth_bound:     [propext, Classical.choice, Quot.sound]

These are standard logical foundations. There is no `sorryAx` or
`Lean.ofReduceBool` dependency. Every theorem has a `#print axioms` command.
