# Table-free early-stop forecasts, including a genuine transient

With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldChamber.olean` and its dependencies.
All eleven modules rebuild strictly in a temporary directory, with
their axiom reports compared. Namespace: `LangtonsAnt.FreshPieces.Fold`.

## Using the detector

`Code.chase B l cap` advances two pointers at rates one and two.
Every fast step is checked by the bit-mask observer. The caller
chooses a cap without computing a pool, catalogue or deadline.

* `.pending`: insufficient cap; the verified prefix is live but
  no meeting has yet been seen. This can occur only below deadline B.
* `.dead i`: i is the first failed local check. The list is not
  productive **at this horizon**. This does not rule out translation.
* `.met k`: k is the first positive meeting index. The whole infinite
  stream is productive at B.

`Code.forecast B l cap` returns an optional plan on a meeting. The
post-race passes find the first cycle index μ and first positive lap λ,
then accumulate their exact clocks and height changes. All these scans
are tail-recursive and retain a constant number of current signatures,
not a visited-set table. Individual signatures and simulation scratch
are not claimed to have constant size. The cap bounds both μ and λ.

`Code.forecast_sound` certifies the plan at **any cap**. With a cap
at least deadline B, `Code.forecast_iff` is complete for productivity.
The deadline is a proved sufficient bound, not a recommended allocation.
`Code.lead_exact` and `Snapshot.onset` characterize the very first
successful list, even if one allows any drift and period.

`Snapshot.predict` and `Snapshot.classify` transfer the result to a
physical snapshot with an initially blank right half-plane and no
future premise. From the predicted time the law is primitive; all
positive translations are exactly its positive multiples. Separate
`Code.Verified` theorems give the result directly for `seed B l`.

## A counterexample to conflating three notions of onset

`Sample.altered` is a specific list, not a claimed realizable cut
history of an arbitrary starting board. Its synthesized ant is an
actual finite-support seed.

* The list is productive exactly for B≥102, yet passes **no** FIFO
  translation test at any displacement or time.
* At B=102, cap 1 is pending and cap 2 meets. The plan enters the
  early phase after one column and two ant steps. Its primitive
  shift is (2,2) in 104 steps.
* `Sample.altered_exact` proves that the seed itself has this
  primitive shift already at time **one**, but no positive shift
  from time zero, even a longer multiple.

The finite observations and poses are checked by kernel reduction on
the verified mask simulator. They illustrate why a first successful
list need not mark the earliest physical preperiod.
