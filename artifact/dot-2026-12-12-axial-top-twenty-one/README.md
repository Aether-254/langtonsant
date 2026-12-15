# Axial upper-wall certificate: budget 21

This extends the earlier budget-20 exclusion by one. The statement
is in the same abstract streamed search, not a stand-alone assertion
about physical periods:

    LangtonsAnt.AxialRails.Search.Stream.topTwentyOne :
      Closed (start false root 2 21)

Use Lean 4.36.0 and Python 3. Put compiled `AxialRailStreaming`
and its prerequisites in an absolute colon-separated search path.
The replay script accesses the two named generator modules from
the sibling axial-traffic and axial-two artifacts.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The Python driver is untrusted. Replay regenerates the proof,
compares its SHA-256, checks the search tree in the Lean kernel,
then imports the result, rechecks the entry-point type and
compares all three axiom reports. The tree has 24,951 nodes:
1,212 pieces cover 23,703 nodes by kernel reduction, and the
remaining 1,248 joins are theorem applications. Splitting on
the first row limits the size of the individual modules.
