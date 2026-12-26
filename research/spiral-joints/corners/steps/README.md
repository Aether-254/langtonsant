# Steps that run into a concave corner

A concave corner reaches the steps 96/176 and 118/198 (`U7`) on the wall after it. `react.rs` lets the concave corners of
[`../../emitters/repair/corners_2.txt`](../../emitters/repair/README.md) meet them in a local model of two long walls.

**A corner can swallow a step and survive**, if the distance is right:

* The 49-turn corner (`VQjC0`) swallows `U7` and becomes a corner 111/151. The 137-turn corner becomes 143/183. One `V` further away the 49-turn corner is lost.
* Five corners in the list swallow the step 96/176, for example 309/269, which becomes 237/317.
* A moving joint and a step that reach the corner in the same lap can both be swallowed: 27 becomes 57, 49 becomes 111/151 (24 survivors among 45,832 cases).
  A fixed joint and a step: 9 among 45,832.

**In no case do more pieces leave than came in.** Where a moving joint stands beside the corner afterwards, the corner had one attached before. So no emitter.

`check_cases.py` replays six survivors, two corners alone and three near misses with a plain ant (`verify_plain.py`): the survivors are still regular after
60 laps, the near misses are lost by lap 27. Every lap is started by hand and its first 96 turns are forced. The painted walls end near lap 95, so losses reported there mean nothing.

**Unfinished:** the run was cut off. Pairs were tried only with distances that differ by up to 8 `V`, and the 118/198 step only with single joints. `Limit` in the logs means neither lost nor
regular within the step limit; these cases were not followed. Not proved, programs not verified, not built into a finite spiral.

    rustc -O react.rs
    PYTHONUTF8=1 python check_cases.py

Written with AI agents.
