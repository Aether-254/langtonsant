# An explicit stronger record envelope

Import `PassageEnvelope`, namespace `LangtonsAnt.FinitePassage`.  This
extends `PassageRate` (artifact `dot-2026-12-12-rate`).  To rebuild with
Lean 4.36 and compare every recorded axiom report, run:

```sh
bash check.sh "$LEAN_PATH"
```

Use an absolute search path containing the already built `PassageRate`
and its transitive imports. No generated tables or external solvers.

For a seed with head and black cells inside the box of radius R, take
any horizon N and write

- L = floor(log₂ floor(log₂ N)), using Lean's log2(0) = 0;
- J = floor(log₂(floor(log₂ L)+3));
- C = max(2L, 4 max(0, L−J−2)).

`charged_alternative` proves that either a translating tail with
read-color agreement has a full initial period ending by N
(`Witnessed s N`), or **every** observation i ≤ N obeys

    C · max(0, ‖position(i)‖∞ − R) ≤ N.

`charged_box_trigger` takes a single violating observation to the
witness.  `finite_support_charged` supplies one initial radius for all
horizons on any finite-support trajectory without a translating tail.
The simpler `nonperiodic_double` replaces the previous L·distance ≤ 6N
with 2L·distance ≤ N. `nonperiodic_fourfold` gives the stronger
large-horizon coefficient directly. These are upper bounds on potential
nonperiodic trajectories, **not** a proof that such trajectories exist,
or that every finite board eventually translates.

## Argument

1. `clipped_flux` amortizes crossings over any family of distinct
   fresh-side cuts; the boundary term uses the current penetration
   into the half-line, not the distance of the start from its edge.
2. `short_accounts` separates the stack-depth cutoff k from the shelf
   deadline parameter. `charge_reach` uses a parameter 8k² so the time
   losses and remaining slots can be paid by the next depth's traffic.
   `charge_scale` solves the resulting integer threshold.
3. Low horizons need a separate argument.  A stack of depth two has a
   normalized second coordinate 2z and occupied its singleton slot for
   at least max(4, 4|z|) ticks. `twin_quadratic` integrates the centered
   sublevel counts: r>0 distinct depth-two cuts at time i need
   r²+4 ≤ i+(r mod 2).  A refined small-depth charge, together with the
   large-horizon argument, proves `double_reach` for every N.
4. The existing finite-passage collision theorem and quarter-turn
   rotations supply physical translation and read-color agreement.
