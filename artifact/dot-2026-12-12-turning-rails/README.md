# Turning rails and the sharp 7/11 endpoint

Import `SnowRatchet`, namespace `LangtonsAnt.Oblique.Clock.Snow.Ratchet`.
Put V(n) = distinct sites queried at times [0,n), B = number of
initial marks. For all natural k and B with

    B ≥ budget(k) := 1 + 3k + ⌊max(k−1,0)²/2⌋,

`family` constructs a duplicate-free finite initial board and n
satisfying

    n + 11k = 8B + 3,    V(n) + 7k = 6B + 4.

Thus `saturate` gives 11 V(n) = 7 n + 10 B + 23. By `offset` every
such example attains the global maximum at its specified B. This
is a sufficient construction range, **not** a necessary budget.
The initial board can vary with the parameters.

## Price obstruction

`Caps p q a b` says q V(n) ≤ p n + a B + b on all finite starts
and at all n. For 3q ≤ 5p and 8p+a ≤ 6q, `sharp` proves

    (∃ b, Caps p q a b)  iff  8p+a = 6q  and  11p ≤ 7q.

Indeed each extra turn adds 11p−7q to the required intercept
at the rail coefficient. No constant rescues that coefficient
above 7/11, even though the board may grow with k. In particular
14 V(n) ≤ 9 n + 12 B + b fails for every constant b.

## Physical construction

`SnowPlay` lets a previously unvisited site be marked on the
*initial* board without changing prior motion. For a certified
return, it relies instead on the forced physical flip. Each
extension is a genuine finite run. The two joints both start
with local heading west and suffix LRRR (R=white, L=black).
The next two readings RL are revisits. The remaining queries
of each joint are certified fresh.

* RLRRLRRR: +8 reads, +6 discoveries, +1 mark, translate.
* RLRLRRLRRLRRR: +13 reads, +11 discoveries, +3 marks,
  quarter-turn and reset the moving frame.

After k turns and their clearing segments, all queries in
coordinates D,F satisfy −1 ≤ D ≤ 1+4⌊(k+1)/2⌋ and
−2−4⌊k/2⌋ ≤ F ≤ 1. The next turn maps (D,F) to (3−F,D).
Exactly 2⌊(k+1)/2⌋ straight joints suffice to clear the front
again. These counts sum to ⌊k²/2⌋ over k turns; the final
clearing segment is optional. Further straight joints absorb
any additional budget.

Run `bash check.sh` for manifest verification, Lean 4.36.0
replay and the axiom audit.
