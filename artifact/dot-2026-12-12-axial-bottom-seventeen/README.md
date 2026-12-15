# Axial lower-wall certificate: 6 cuts, budget 17

The statement is in the abstract streamed search, not a stand-alone
claim about physical periods:

    LangtonsAnt.AxialRails.Search.Stream.bottomSeventeen :
      Closed (start true root 5 17)

Use Lean 4.36.0 and Python 3. Put compiled `AxialRailStreaming`
and its prerequisites in an absolute colon-separated search path.
The replay script takes the untrusted Python search and cycle encoder
from the sibling axial-traffic and axial-two artifacts.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The Python scripts are untrusted. Replay regenerates the seven modules
and their dependency order, compares all SHA-256 values, checks the
search tree in the Lean kernel, then imports the result, rechecks
the entry-point type and compares the axiom reports for all exports.

The tree has 41,657 nodes, including 11,263 cycle witnesses. The
1,274 reductions cover 40,329 nodes. The other 1,328 nodes are
theorem applications. Once a proof subtree reaches a size threshold,
the sharder exports its exact job path in a separate module. The
parent module invokes the corresponding theorem at the required path,
rather than rechecking that subtree by reduction.
