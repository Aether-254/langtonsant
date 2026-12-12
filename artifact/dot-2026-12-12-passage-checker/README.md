# Executable finite-passage certificate checkers

`checkPair` verifies a supplied pair of fresh cuts in one pass through a
finite initial board. It records the x+y values on the arrival cells of
eastward crossings, with the newest first. `checkCenteredPair` chooses the
origins from the oldest crossing in each list. A soundness theorem converts
a successful check into the precise translating-tail and read recurrence
guarantees. The packed version is sound under its explicit initial
whiteness hypothesis and fails if a simulated read leaves the finite
window; no artificial boundary update is used.

A kernel-checked concrete example certifies a 418-step prefix with southeast
drift (2,-2), both for the explicit finite-board test and the packed Boolean
test. An optional executable regression also observes a positive check at
time 10,391 for blank with south heading and cuts 20 and 22, centered at
13 and 17 respectively (drift (2,2)); that particular computational run is
not supplied as a kernel-evaluated theorem.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-passage-checker/check.sh`.
