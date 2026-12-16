# Two long stretches of the actual orbit, joined by a phase-49 flip

Work in `LangtonsAnt.Bilateral.Active.Sweep`. This is a conditional
consequence of **all three** hypotheses of `ActiveException`:
no physical translation on a suffix, cofinally many times with at
most k currently active marks, and `Debit.Floor k` (every finite
failure of standardness has at least k active marks). Active means
black now and queried from now on, including the current instant.

## The one-mark branch

`alternative` gives a common cofinal selection and a fixed smaller
finite standard core. Either at least two marks drop from the k
budget, or exactly one drops and `Deep` holds. The latter describes
an actual outbound and returning episode, not just a comparison
between hypothetical entry states.

First move each snapshot n to the origin facing north. In this frame
fix the core's protected entrance time a, origin x and heading d.
There are fixed constants b,t and one fixed point q and heading f
in this **second**, seed-entry frame. At every sufficiently late
selected snapshot the episode has some depth increment m, tending
to infinity along this selection. Write

    i = 104·(b+m+13)+49,    j = t+104m−52421.

Then, with times relative to n:

1. From a, exactly i initial standard reads precede a white-to-black
   mismatch at a+i. The poses through that hit follow the seed path
   in the entry frame, heading southwest in the large.
2. From a+i+52,421, exactly j standard reads precede another such
   mismatch at a+i+t+104m. The second stretch is the coupled
   northeast return; no recovery after that second hit is assumed.
3. The second hit has fixed endpoint and heading in the snapshot
   frame: `world d x q`, `rotateDir d f`. Its time is a fixed offset
   plus **208m**. This site is black already at time a of the actual
   snapshot and is not queried between then and the return. In the
   entry frame q.x+q.y>0 and 68≤q.x−q.y≤78.

`Trip.original` converts back to the orbit's absolute coordinates.
The snapshot origins and headings can vary: this is not an assertion
of a loop through any fixed absolute point. Both exact words can be
made arbitrarily long in the same episode (`Deep.words`). If the
positive part of that return lane is white in any such entry frame,
`clear_lane` rules out the one-drop branch. None of these necessary
conditions assert that a counterexample exists.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveMirror` and its dependencies. Both local modules are rebuilt
and all 23 theorem axiom reports compared exactly.
