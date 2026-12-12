# A forced three-column retreat in every four consecutive fresh record gaps

Directional statements are formulated for east records. `StripRetreat.lean`:
if the first four successive gaps between fresh records all stay within two
columns of their latest record, their exit palettes are inconsistent. Thus
at least one gap retreats by at least three columns. The narrow second and
third gaps, if they occur, are exactly 6 and 10 steps.

The exterior excursions in the auxiliary strip tile proof have unbounded
duration. The finite calculation only checks the local three-column tile,
not a truncated ant run.
