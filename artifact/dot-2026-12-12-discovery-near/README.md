# The all-fresh maximum is within two queries of an explicit witness

Import `SnowWindNear`. Namespace:
`LangtonsAnt.Oblique.Clock.Snow.Winding.Near`.

For exactly B distinct initially black cells and no radius condition,
let N be the number of queries in [0,N). Every queried site must be
new, but the position at time N itself is unrestricted. Define

    L(B) = 2B + 1 + floor(sqrt(8B+4)).

* `witness` gives a seed attaining L(B) while using all B marks.
* `within_two` proves there is j ∈ {0,1,2} such that a length N
  is feasible **iff N ≤ L(B)+j**. Thus the exact maximum differs
  from the displayed construction by at most two; this theorem does
  not select j.
* The upper bound uses the discovery-compass quadratic inequality
  alongside two integer radii and the white-discovery inequality.
  It does not require all initial marks to be queried.

## Leading terms

Write E=max(N−2B,0) and D=|2W−N|, where W counts initially white
queries. All coefficients and constants below are natural numbers.

* `ink_iff`: a uniform qE² ≤ aB+C over all such finite seeds exists
  exactly if q=0 or a>8q. A choice for a>8q is
  C=32q²+32q+3. Equality a=8q with q>0 is excluded by the
  trimmed family, where E²−8B=2E+3 is unbounded.
* `time_iff`: a uniform qD² ≤ aN+C on arbitrary boards exists
  exactly if a≥4q. The four-cut bound gives C=24q, including at
  equality. The witness has D²−4N=3−2D and rules out a<4q,
  not equality itself.
* In the parent namespace `Winding`, `iff_slope` gives the exact
  existence condition for a uniform qN ≤ pN+aB+C:
  q≤p or a>2(q−p), assuming V=N. It is not a criterion for
  arbitrary revisiting trajectories.

The examples use different finite seeds as B grows. They do not
imply infinite self-avoidance from any single finite start.

Run `bash check.sh` for the manifest, strict replay and audit.
