# Unclocked forecasts: exactly 104 read tags, 416 position tags

Import `RibbonSites`, namespace
`LangtonsAnt.FinitePassage.Span.Ribbon.Survey`. Replay with
`./check.sh <absolute-search-path>` containing `RibbonOnline` and
dependencies. Supply `plans_verified` from `RibbonCompactVerified`
for the finite `Plans` premise.

## What information is free?

`Anonymous out small K k` concerns a single decoder for **all**
observations N≥T+35 after a positive record test based at any t≥K.
The decoder knows the test type and cutoff K. It receives exactly:

1. the current absolute historical rectangle at N;
2. one symbol chosen from k values.

The symbol may depend on the entire history, with no constraint on how
it is chosen. The decoder does **not** see the current timestamp, test
origin, clock phase, retained record bits, old rectangles, initial
envelope, head or board. Forecast offsets j start at zero. This is the
worst-case size of an auxiliary alphabet for output decoding, not a
lower bound for test recognition or for observers with free clock data.

The 96-probe test (small=true) requires `Broad` at t and has T=t+417.
The 168-probe test has T=t+2291, with no breadth/start guard. The
initial black set must be inside the declared envelope in both cases;
the historical rectangle includes that envelope and head positions.
Only already successful tests are under consideration.

## Results

* `read_count`: all reads at N+j iff k≥104.
* `anonymous_poses`: absolute positions and headings at N+j iff k≥416.
* `anonymous_sites`: just the absolute positions queried at N+j, with
  no heading or color output, still iff k≥416.

The upper symbol is the phase r=(N−T) mod 104 for colors; for poses,
`pack` combines r with the two bits saved at the last growth by
`Survey.cache`. `display` reconstructs poses from the current frame.
If r is free, this 416 lower bound does **not** apply.

For sharpness `exemplars` uses a common origin and a common current
square for every phase and heading, with N=T+104+r. Absolute N differs
across phases. These are different physical examples, not a claim
that an internal code happens to take 416 values. The first 104 reads
distinguish phases by the certified seed's minimum read period.
The first 105 headings identify the initial heading and these reads.
For position-only forecasts the incoming direction at offset zero is
the one seen again on the step from 103 to 104; all later headings can
be read directly from successive positions. Thus the same distinction
can be made using actual queried sites alone.
