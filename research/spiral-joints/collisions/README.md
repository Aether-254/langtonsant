# Collisions of joints and steps on one straight wall

`m` = moving joint 62/134, `j` = fixed joint 44/76, `s` = step 96/176. They move at +2, 0 and -2 squares per lap in the ant's direction. `m0:20 j0:4 s0:4` means:
the piece the ant meets first is `m` with its first lap word, 20 `V` before it, and so on. Local model: one long wall, every lap started by hand.
Not proved; the program is not verified.

**Two pieces that meet are always lost** (240 cases: `m` and `j`, `m` and `s`, `j` and `s`, 4 to 23 `V` between them, all lap phases).

**Three can survive: if `m` and `s` reach `j` at the same time, the three become one step 118/198**, the step `U7` of [`../moving/`](../moving/README.md). This
happens for `j0 s0` with equal gaps and for `j1 s1` with one `V` more between `j` and `s`, with either phase of `m`. It is lost if a gap is off by one `V`. A separate
plain ant without forced turns ran two of these starts for 61 laps (`results/start_mjs_1.txt` is one).

No surviving case has more pieces after than before. So this is no emitter; it removes joints. It has not been built into a finite spiral.
Trains of 4 to 6 pieces were only sampled (22,017): every survivor contains this triple.

    rustc -O train.rs
    ./train ../corners/multi_lap control|match|pairs|tri|core|core2|quad SECONDS
    PYTHONUTF8=1 python verify.py "m0:20 j0:4 s0:4" 70 ../corners/multi_lap start.txt

Written with AI agents.
