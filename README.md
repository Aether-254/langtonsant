# Langton's Ant: Lean 4 formalization and research notes

This repository contains Lean 4 (v4.36.0, no Mathlib) proofs and research notes about
Langton's ant, in particular the structure of periodic highways reached from finite initial states.

- `drafts/proof-status.md` (in Chinese) lists every result, its trust base and its source.
- The default libraries `LangtonsAnt` and `PeriodicWords` are pure kernel proofs whose axioms are
  only `propext`, `Classical.choice` and `Quot.sound`. `scripts/ProofAudit.lean`,
  `scripts/Checks20261123.lean` and `scripts/CacheDichotomyChecks.lean` audit the core and recent
  pure-kernel modules.
- `PeriodicNative` modules use `native_decide` and therefore also trust the Lean compiler; they are
  kept separate and labelled.
- `SingleBlackEarly` and `SingleBlackFull` are large kernel certificates. Do not build them with
  plain `lake build`; see the comments in `lakefile.toml`.
- `research/` holds dated working notes. Statements there are paper proofs or experiments unless a
  Lean module is cited.

The highway conjecture for finite initial states is false. Benjamin Gundersen published the first
counterexample, with 741 black squares, on 2026-12-16
([code and proof](https://github.com/404RubberDuck/langton-ant)). `HighwayCounterexample.lean`
proves `not_highwayConjecture` for the model used here, from the 12-square start of
[Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12). That start and its proof are
in `TwelveSquareSpiral.lean`, third-party code under the MIT license, adapted by its author from
[offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97). Notes and docstrings written
before this result call the conjecture open. Whether a periodic highway other than the standard
one can arise from a finite start is still open here.

`ConcaveCornerOrbit.lean` (`lake build ConcaveCorners`) proves that two infinite families of concave
corners reproduce themselves lap after lap between infinite spiral walls. Related experiments are in
`research/spiral-joints/`.

More on expanding spirals, all pure kernel proofs that must be built explicitly:

- `WallMemory.lean`, `WallMemoryFinite.lean` (`lake build WallMemories`): the walls store bits. For every
  finite bit string there is a finite start that never becomes periodic and repeats the bits in its
  turns for ever.
- `WallWrite.lean`, `WallWriteX.lean` (`lake build WallWriting`): in the run of the 12-square spiral,
  three flips per bit write any string into a wall, in many places at once; three other flips clear a
  bit and four restore the clean wall. The flips come from outside.
- `LShapedSpiral*.lean` (`lake build LShapedSpirals`): finite starts whose spirals have the outline of
  an L, a T and a plus for ever.
- `MovingJoint*.lean` (`lake build MovingJoints`): a joint that moves along the wall for ever, on an
  infinite wall and from a finite start with 564 black squares.
- `DataWalls.lean` (`lake build DataWalls`, about 4 GB of memory): two families of infinite walls that
  carry any sequence of pieces, copied by every lap, and twelve periodic walls. No finite start with
  such a wall is known, apart from the usual wall `V`.
- `JointChain*.lean` (`lake build JointChains`, slow): for every number of joints from 6 upwards, in pairs,
  a finite start whose spiral uses up all of them at its concave corner and is a regular spiral afterwards.
- `JointMessage*.lean` (`lake build JointMessages`, slow): the same with free distances between the pairs, so that a
  finite start carries any list of numbers and the ant reads it. `research/spiral-joints/message/` writes a text this way.

Searches by programs that are not verified: `research/spiral-walls/` (other walls and corners),
`research/spiral-joints/emitters/` (corners that would send out joints), `research/period-138/` and
`research/period-156/` (a second highway), `research/small-starts/` (fewer than 12 black squares).

Copyright (c) 2026 Aether-254. All rights reserved.
