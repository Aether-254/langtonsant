# Complete necessary traffic roster through period 134

For finite support, displacement (3,y), and positive period P ≤ 134,
the east-entry counts at consecutive sufficiently far cuts repeat
with period three. The only remaining cyclic profiles allowed by the
proved arithmetic constraints are:

| P | East-entry profiles, up to cyclic shift |
|---|---|
| 126 | (11,11,11), (10,11,12) |
| 130 | (11,11,12), (10,11,13), (10,12,12) |
| 134 | (11,11,13), (11,12,12), (10,11,14), (10,12,13), (10,13,12) |

In particular, the (9,11,13) possibility previously allowed at 126
is excluded. The new nine-entry detector forces every class to have
at least ten entries. If a class has ten, the transfer inequality
forces its predecessor to have at least twelve, and no second class
can have ten. The exact total is (P+6)/4.

These are necessary conditions only. None of these nonstandard
profiles is asserted to occur.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
prebuilt `NonetCapture`, upgraded `Profile126`, `Clock42Verified`
and `WakeTransport` modules and their dependencies.
