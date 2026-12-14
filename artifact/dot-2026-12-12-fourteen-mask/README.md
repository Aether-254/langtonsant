# Checked masked replays of paired-diagonal launches

The replay can share a single visible path across many tapes.
`ReplayMask.replayTrace` records a care mask and accumulated flips
while ignoring seed stops. If an actual tape agrees with a reference
on the care mask, `replay_agrees` says that actual replay either
detects a seed early or has the same recorded termination, with west
output equal to the actual tape XOR the recorded flips.

For a prescribed prefix length, `replayFlight` records the frame
as well as the read mask and flips. `loop_from_flight` gives the same
early-seed alternative or exact suffix continuation.
`replay_seed_of_flight` allows the final seed predicate to be tested on
the actual tape after the recorded flips, without retracing the prefix.

These are acceleration lemmas for certificate checking. They do not
supply a closed control graph or classify span 14 by themselves.
Lean 4.36.0; supply the precompiled fourteen-seed packet and its
transitive dependencies to `bash check.sh "$LEAN_PATH"`.
