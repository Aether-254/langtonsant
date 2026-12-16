# Seven discoveries per unit of maximal drift

Import `BasinRibbonVerified`, namespace `LangtonsAnt.Basin.Ribbon`.
This packet discharges the outstanding `Basin.Ribbon.Checked`
premise of the paired-column reduction. It makes no claim about
similarly named plans or graphs.

## Physical cut

Suppose the head starts strictly west of column X and the entire
half-plane x≥X starts white. Let the position at time N have
x≥X+9. In the queries at times 0 through N−1, at least one holds:

* at least seven different queried heights at X;
* at least eight different queried heights at X+1.

This is `ladder`. More precisely, if the seven at X do not exist
then the six there form a band Y,…,Y+5. Put a=(axisParity s−X−Y−1)
mod 2. All heights Y+a−1 through Y+a+6 occur at X+1
(`checked.fan`). The two footprints are in the same prefix;
there is no imposed order between the sets of witnesses.

## Consequences

* For a translating tail of positive period P and displacement v
  from a finite-support start, let M=‖v‖∞. Then the steady
  P-step increase K in the number of distinct queried sites obeys
  **7M ≤ K** (`rate`, `pays`). Equivalently the number of occupied
  full-drift classes has this lower bound (`floor`).
* For an arbitrary initial board, choose any two head positions
  i,j≤N. Set D=‖p_j−p_i‖∞. Let V count distinct sites queried in
  [0,N), C the number of those black at time zero, and Q the
  number of distinct projections of these C sites onto the axis
  that realizes D (x in a tie). Then `diameter` gives
  **7D ≤ V + 25Q + 50**. For i=0,j=N, `endpoint` gives
  **7D ≤ V + 25Q + 26**. `cost` gives the short-distance form
  with left side min(1,D)+3(D−1)₊+2(D−3)₊+2(D−9)₊ and no
  additive constant. In `any_window` these measurements restart
  at time i, including the coloring, and use C in place of Q.
* For arbitrary translating backgrounds, project the initially
  black discovery phases onto the same signed axis modulo M as
  in Basin.Screen. If A_w counts the cyclic forward windows of
  width w meeting these marked residues, `exact_mask` yields
  **7M ≤ K + A₁ + 2A₃ + 2A₉**. Counting marked residues q and
  starts of marked runs f gives `by_runs`:
  **7M ≤ K + 5q + 20f**. The scalar steady initially black
  discovery gain C instead gives `limit` with surcharge
  [min(1,M)+2 min(3,M)+2 min(9,M)] C.

## Finite closures and replay

Each bank state gives a mask of current ink in a 9×12 rectangle
and a mask of observed target heights at X+1. Three possible
east entries are checked in each state. The zero bank has 98
states (31 slices; 3,117 moves); the one bank has 141 (27 slices;
2,715 moves). The 58 kernel checks are combined by list identities
in `BasinChunks`; they establish the original `Valid` propositions,
not a weaker cutoff. An out-of-room read or exhaustion of fuel
would fail a checked transition. No count of hypothetical launches
is used to justify the physical theorem.

With Lean 4.36.0 and prerequisites named in `check.sh` already on
LEAN_PATH, run `bash check.sh --direct` to verify sources, compile
in a fresh directory, audit axioms and compare both banks. The
Python generator is only a reproducibility aid; the ordinary
kernel verifies the tables independently.
