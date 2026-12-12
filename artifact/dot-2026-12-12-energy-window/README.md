# Finite standard-highway capture after 17 or 18 columns

The certified diagonal window now needs just **17 columns** of forward
advance at span 12, or **18 columns** at span 13, with west lookback
five and six columns respectively. The window checks a finite prefix,
not eventual confinement in advance. Detector acceptance and the
standard-highway condition are equivalent for some observation time,
not universal for all inputs.

A new 43,818-row local-energy table is certified by 343 Lean kernel
chunks. Every nonterminal replay explicitly pays for its movement or
ends in an actual boundary exit, a west checkpoint, or a standard seed.
Failure to find a continuation is not accepted by the verifier.
See [ENERGY17.md](ENERGY17.md) for the finite statement and semantics.

The finite detector also proves a tighter span-14 obstruction: both
rims must appear among each block of 25 horizontal residues for a
hypothetical nonstandard diagonal translating tail.

Run `bash check.sh <LEAN_PATH> <writable-output-dir>` with the older
width-twelve checker, WesternEpisodeData and supporting modules
(including SpanFourteenRims, WideWindowBridge and CertifiedWidthTwelve)
already compiled. The three local overlays only expose previously private
helper declarations; the existing published packets are unchanged.
