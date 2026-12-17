# A straight rail between two spiral arms

Import `SnowPierRail`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier`. Choose natural
i,j,A,C,l with i²≤A and j²≤C. The theorem `span` constructs one
finite initial board with exactly B distinct marks, all queried
during [0,N), and the following counts:

    B = A+C+l+2,
    N = 2B+6l+2(i+j)+6,
    V = 2B+4l+2(i+j)+4.

Here V is the number of distinct queried sites. In particular
3V−2N−2B=2(i+j).

The first arm ends at (0,−1) heading north in the local frame,
with all its prior queries strictly below y=−1. The seven fresh
queries LRRLRRR start at that open endpoint and leave the
required gate, pose, and four-bit cue. Their two black reads
charge exactly two marks.

Each of the l straight blocks accounts for two forced returns and
six new queries. After the last gate there are two more forced
returns, one fresh white seam, and the reflected reversed arm.
The first arm and every previous rail block stay below the
second arm; at seam height the x constraint also excludes the
seam itself from earlier queries. All intermediate initial marks
are old queried sites. The final reverse list uses the original
arm's bits in reverse order, with the change of handedness
cancelled by reflection.

Run `bash check.sh` for a strict replay and axiom audit.
