# Kernel certification of the width-ten and width-eleven cases

The generated roster has now been completely checked by Lean 4.36.0.
All 922 proof chunks and their final composition were accepted using
`decide +kernel`, not native decision axioms. The original 117,907
suffix rows were encoded by a dictionary, and the state-generation
program itself need not be trusted. See the exact input and generated
source fingerprints in `run-manifest.txt`.

* `width_ten_classification` proves that every finite-support orbit
  eventually confined to a diagonal strip of span ten is eventually
  the standard 104-step, two-cell-diagonal translating highway.
  The strip may be in either orientation.
* `span_eleven_standard` also proves the corresponding span-eleven case
  in the sum coordinate; a 90-degree rotation covers the other
  diagonal. This uses the verified parity trim.
* `finite_eleven_rectangle_standard` gives a finite observation
  certificate, with the stated initial whiteness and rectangle
  hypotheses. It does not require future confinement.
* `standard_iff_detector` and `detector_dichotomy` prove that the
  executable detector accepts some observation exactly on standard
  finite inputs; on those inputs it accepts every sufficiently late
  observation. It never accepts when the input is nonstandard.
* `conjecture_iff_speed_and_width` and `conjecture_iff_detector`
  give two exact reformulations of the remaining global conjecture.
  **Universal strip capture or universal detector acceptance is not
  proved.**

A strip of span ten means the eleven integer levels B through B+10.
The full reproducible check, from the repository root with Lean 4.36.0:

```sh
bash artifact/dot-2026-12-12-certified-width-ten/check.sh /absolute/check-workdir
```

The script reuses an unchanged generated proof tree on resume; it
checks the TSV hash, compiles proof chunks in bounded parallelism, then
compiles the final proof and audits the public theorem dependencies.
The generated 178-MB TSV and generated proof tree are produced on
demand, not committed. They were retained throughout the reference
verification. Only standard Lean axioms are reported by the final audit.
