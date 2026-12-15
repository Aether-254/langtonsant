# A 23-site trigger and sharp 87-read corner threshold

Import `RibbonEightySeven`. The chart is centered at the actual head,
at `u=1,v=5`, facing `d`, and `e` is to its left. The guard says that
in these centered, east-facing coordinates **all** sites with `x≥0`
or `y>5` are initially white. It is not enough merely to test a
small collection of empty cells.

With that guard the following are equivalent, even for arbitrary
infinite boards:

* the 23 prescribed sites in `Paint.dots` match (13 black, 10 white);
* the first 87 reads match the standard word starting at phase 95;
* every read matches that phase forever.

The previous packet gives necessity and the 104-step trace. Here
`Paint.Portal.roll` proves that its endpoint renews both the guard and
all 23 requirements, after translation by (2,2) in local coordinates.
`Paint.portal_physical` proves physical translation of period 104 from
time zero and a `StandardHighwayFrom` starting at time 9 with the same
explicitly rotated drift. It does not need a finite-support premise.

`Paint.sharp` proves the threshold of 87 for perpetuation of the
prescribed read phase. Its finite-support counterexample at 86 changes
the site (−3,1), first queried at time 86. This is not a claim that
the example cannot become standard at some later time.

Run `./check.sh <lean-path>` with `RibbonExact` and its dependencies
already built. The script compiles each module strictly, checks all
reported axiom sets, and requires no generated numerical search.
