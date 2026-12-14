# Fast clipping of paired-diagonal observer masks

`FourteenFastClip` separates the old hidden mask from the newly visible
tape bits. Retained hidden bits use two short shift-and-mask cases,
then vanish. The visible part uses six two-bit lanes, with their order
reversed for the upper corner. Lean proves the fast expression is
exactly `Corner.project` for every input, not just reachable masks.
`project_split`, `project_retained`, `fastClip_eq_project` and
`fast_project` are in `LangtonsAnt.Fourteen.Corner`.

Replay with Lean 4.36.0 and an absolute colon-separated `LEAN_PATH`
containing the precompiled fourteen-driver and fourteen-mask dependencies.

`FourteenReplayBudget` proves that increasing the permitted number
of forward pairs does not change a completed masked path. A successful
masked prefix is likewise preserved at any larger aperture budget.
