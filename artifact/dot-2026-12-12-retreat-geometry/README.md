# Exact three-column excursions and late record retreats

`StripLadder.side_return` classifies an excursion entering downward
at the right wall of a three-column strip and later returning through
the top. It never uses the far-left column, takes exactly 4d+2 steps
at depth d, and restores the whole board except for the two tip cells.
This is an arbitrary-board lemma, not a time-bounded enumeration.

`RecordRetreat` gives a fixed signed axis on which at least one in
every four sufficiently high fresh record gaps retreats three columns.
For a translating tail the obstruction holds in every block of four
consecutive residue classes modulo the eastward displacement.
