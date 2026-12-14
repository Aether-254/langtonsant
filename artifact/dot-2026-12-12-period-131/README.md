# Periods below 132 on a finite-support ant

A positive physical translating period or eventual read period less
than 132 is 104 and leads to the standard highway. A consistent cyclic
word of length less than 132 also has length 104.

Dawn leaves only signed diagonal (2,2) at period 128 in this range.
The present certificate uses a 132-tick clock with an exact four-tick
seam allowance because the true period is 128; both paired crossing
accounts receive a one-unit reserve. The already certified upper
query handles an upper seven-cut mass of at most 34. Otherwise the
lower seven-cut mass is at most 29, and the independent lower
query below excludes span ≥14 using the certified upper charge chart.
The lower search tests 1,595 prefixes and 2,477 proposals in 134
kernel-checked partitions; the external trace used to split the proof
is not trusted.

The supporting module `WideSeamReserve` proves that two opposing
odd-length charge windows leave a middle gap charging two per cut.
In particular, a period-132 word of span at least 16 has upper
seven-cut mass at most 34 or lower seven-cut mass at most 27.
This reserve does not certify either case at period 132.

Import `Exact128Verified`. No existence or classification is
asserted at period 132 or above, and no ultimate periodicity of a
general finite initial configuration is implied.

Replay with Lean 4.36.0 and `bash check.sh "$prior_olean_paths" /new/build/path`.
The direct dependency packets include Dawn, balanced-clock, rank-chart,
wide-chart-certified, wide-top-certified, and odd-transit. Finished
modules are cached in the build directory for resumption. The kernel
replay can take substantial time.
