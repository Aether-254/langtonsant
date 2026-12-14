# Eleven units per seam at arbitrary diagonal displacement

For a consistent cyclic word of period P with displacement (k,−k)
and span W measured by x+y,

    11 W ≤ 2 P + 14.

This improves the earlier all-winding inequality 16 W ≤ 3 P + 24.
It is a necessary condition, not a classification, and does not assert
existence at equality. W is the difference of extreme levels, not the
number of levels. The rounded price uses P/2 ≡ k mod 2. Neither the
winding nor the number of visited lanes is restricted.

All results are in `LangtonsAnt.OddTransit.Pelagic`.

* `compatible` establishes the four slot-count test for **one named
  lane** at any level. The test uses the stable-rank order with
  artificial timestamps on that lane alone. `incoming` and `outgoing`
  transfer actual counts across a cut.
* `pressure`: an odd row with both matched whites facing one side, no
  other white on that side, and nonaligned transits forces at least five
  crossings into the facing odd layer. For coinciding transit lanes it
  forces seven. For the opposite alignment it forces six. Only two or
  three named lanes are needed. In particular, `no_double` charges at
  least ten visits to a layer between two such facing rows.
* `even_bound`: the two side counts at an even level differ by a factor
  of at most three. Any phase missing both ports on a given side must
  be a black bounce and thus has a distinct white predecessor on the
  same translation class.
* `revenue` complements Gulf's small-row checks by a kernel-reduced
  five-white decision and removes any special winding assumption.
  `seam` assigns the same guarantee across larger rows: eight visits
  can pay nine units down when at least five departures go down, since
  only three remain for the upper side, where pressure rules out the
  lowest partner charge. Otherwise eight in each direction suffice.
* `inward_price` retains eight units at the lower wall and seven above.
  Doubling the ledger and shifting one unit per face gives a uniform
  allowance of fifteen at both ends. The telescoping argument gives
  the claimed bound.
* `period_width` is the cyclic-word theorem. `physical_width` and
  `difference` cover finite-support translating tails with equal
  absolute displacement coordinates in any diagonal orientation.

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` here with the
compiled prerequisite packets (including Gulf) on the absolute search path. It verifies hashes, compiles the twelve
modules strictly in dependency order, and audits the public axioms.
