# Corners run backwards

The ant can be run backwards: put it one step back, turn it round, and it retraces its path. A concave corner run backwards is a convex one, and convex corners are
what is missing for the walls made of `B` and `X_k` ([`../more-walls/`](../more-walls/README.md)). This folder asks which convex corners can be had that way.
**None was found.** Nothing here is checked by Lean, and the search programs are not verified.

## What is proved on paper

[`PROOF.md`](PROOF.md), written by one AI agent and read by another:

* **Wake law.** For a periodic wall that grows into white, the number of black squares it leaves behind for good, per period and cycle of laps, is the number of `R` minus
  the number of `L` in the words of the cycle. It is a multiple of 4.
* So `B` leaves only white and each `X_k` leaves 4 black squares per lap. What a wall leaves behind becomes the outside when it is run backwards. **So no periodic wall
  containing an `X_k` can be run backwards into a white outside**, and no convex corner for `X_k` comes from a concave one that way.
* **`B` to `B`:** a concave corner on a white outside that repeats every m laps leaves m mod 4 black squares per repeat, so its trail can be white only if 4 divides m.

This does not say that `X_k` has no convex corner. A direct one may leave its black squares inside the spiral.

## What was searched

Concave corners **on a white outside that leave a white trail**, between walls that leave only white (`E4`, `E48`, 36/36/56, `V`, `W16`, `L20a`, `L20b`, `W24`, `W48b`, 32/32).

This is narrower than needed. Run backwards, such a corner is convex and white on *both* sides. For a spiral only the outside has to be white, and
the known convex corners of `V` do leave squares inside. Dropping the white outside of the concave corner gives back the ordinary search for convex corners, so nothing new
is gained from running it backwards.

* `words_white.rs` exhausted `E4` to `E4` with m = 4 up to 18 turns at the corner, `E48` to `E4` and `L20b` to `W16` with m = 1 up to 28 turns, and six more pairs with m = 2
  up to 14 or 16 turns: none.
* `back_white.rs` exhausted small windows for `E48` to `E4` and `L20b` to `W16`: none. The window (7, 5) of the second pair was stopped at 3 million states.
* `repair_white.rs` and `repair_anneal.rs`, random repair, about 58 million runs on 28 pairs, 45 or 60 seconds each: none. This does not rule anything out.

By-products are concave corners between different walls, all with black trails: `E48` to `E4`, `L20b` to `W16`, `W24` to `W16`, `W48b` to `W16`, `W16` to `L20a`.
`verify_concave_plain.py` runs each for 60 laps and back again with a plain ant.

## Running

    PYTHONUTF8=1 python test_wake_law.py            # the wake law on 28 walls, plain ant
    PYTHONUTF8=1 python trail_mod4.py               # which pairs and periods allow a white trail
    PYTHONUTF8=1 python check_known_trails.py       # the same rule on the corners of ../corners/
    PYTHONUTF8=1 python verify_concave_plain.py
    PYTHONUTF8=1 python reproduce_control.py
    PYTHONUTF8=1 python analyze_corners.py          # the 15 corners from X_1 to E4, backwards
    rustc -O -C target-cpu=native words_white.rs    # same for the others (walls_white.rs is only a module); commands: results/

Written with AI agents (Gemini, Claude).
