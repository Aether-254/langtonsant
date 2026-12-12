# Exact dwell capacity of every four-column rectangle

The maximum number of consecutive positions inside 4-by-H is exact
for every height:

| H | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| capacity | 0 | 2 | 18 | 28 | 46 | 64 | 86 | 104 | 146 | 156 | 206 | 224 | 266 |

For H ≥ 13 the capacity is **34H − 150**. The upper bound holds
on arbitrary initial boards. For every height and translate, the
capacity is attained with finite initial support. The count is of
positions, not transitions.

The small heights use a checked finite row tariff and a finite
trajectory witness at each height. Tall heights use the preceding
weighted-trie upper bound and the exact tape construction.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `StripFourWitness` and `StripFourScan` from strip-four-tall.
One checker has a 4,096 MB memory limit. Optionally regenerate the
short tables with `generate_strip_four_short.py low|high` and the
strip-four-tall folder on the Python search path.
