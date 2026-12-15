# Axial lower-wall certificate: budget 14

This extends the earlier budget-13 exclusion by one. The statement
is in the same abstract streamed search, not a stand-alone assertion
about physical periods:

    LangtonsAnt.AxialRails.Search.Stream.bottomFourteen :
      Closed (start true root 4 14)

Use Lean 4.36.0 and Python 3. Put compiled `AxialRailStreaming`
and its prerequisites in an absolute colon-separated search path.
The replay script accesses the two named generator modules from
the sibling axial-traffic and axial-two artifacts.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The Python driver is untrusted. Replay regenerates the proof,
compares its SHA-256, checks the search tree in the Lean kernel,
then imports the result, rechecks the entry-point type and
compares its axiom report. The tree has 15,561 nodes: 438 pieces
cover 15,098 nodes by kernel reduction, and 463 remaining joins
are theorem applications.
