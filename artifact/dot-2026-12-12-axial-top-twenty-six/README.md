# Axial upper-wall certificate: 4 cuts, budget 26

The statement is in the abstract streamed search, not a stand-alone
claim about physical periods:

    LangtonsAnt.AxialRails.Search.Stream.topTwentySix :
      Closed (start false root 3 26)

Use Lean 4.36.0 and Python 3. Put compiled `AxialRailStreaming`
and its prerequisites in an absolute colon-separated search path.
The replay script takes the untrusted Python search and cycle encoder
from the sibling axial-traffic and axial-two artifacts. It also uses
the generic sharder in `../dot-2026-12-12-axial-bottom-seventeen/`.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The Python scripts are untrusted. Replay regenerates the thirteen modules
and their dependency order, compares all SHA-256 values, checks the
search tree in the Lean kernel, then imports the result, rechecks
the entry-point type and compares the axiom reports for all exports.

The tree has 83,487 nodes, including 28,017 cycle witnesses. The
3,915 reductions cover 79,493 nodes. The other 3,994 nodes are
theorem applications. Once a proof subtree reaches a size threshold,
the sharder exports its exact job path in a separate module. The
parent module invokes the corresponding theorem at the required path,
rather than rechecking that subtree by reduction.
