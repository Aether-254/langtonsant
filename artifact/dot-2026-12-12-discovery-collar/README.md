# A concave first-knot entrance traps the starting viewpoint

Namespace `LangtonsAnt.Oblique.Clock.Snow.Winding.Collar`. This is
a statement about a turning **path**, not necessarily a physical ant.

Let j=i+L, L=n+2. Suppose the positions before j are distinct and
p(j)=p(i). Close the erased ring with the bit imposed by the two
cyclic directions at i. If its signed turn is +4, i>0, the original
bit at i is false and that closing bit is true, then:

* `inner`: the doubled winding index of the ring seen from p(0) is
  exactly 2. Both orientations of the displacement from the viewpoint
  are summed. The viewpoint p(0) is off the ring in this statement.
* `box`: every vertex of the ring, including the repeated endpoint,
  lies in the coordinate square of radius L about p(0). For i=0 the
  same box assertion holds simply by the path length, and the two
  conditions on the bits are then unnecessary.

The proof uses the earlier half-grid ray calculus. The view can move
along the prefix without crossing a vertex (`transport`, `along`).
From the knot itself, the open middle arc avoids both the knot and
its predecessor. Moving its viewpoint and restoring the two omitted
edges gives the exact identity T=4I−4 at the predecessor (`entrance`).
Outside any side of the vertex rectangle, I vanishes by telescoping.
No separation theorem or floating-point computation is used.

Run `bash check.sh` with the repository and sibling packets present.
The axiom report concerns the two new modules only.
