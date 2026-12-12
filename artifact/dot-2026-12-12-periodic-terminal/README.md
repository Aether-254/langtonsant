# Exact time transport and terminal launches

Along a translating tail with period P and positive horizontal drift m,
the ordered times of cut crossings translate by +P when the cut moves
by +m. This holds in both directions. For cuts beyond the observed
transient, it is an equality of complete finite-prefix crossing lists,
not just an equality of counts.

Every excursion into an eastern half-plane that starts within the
tail and returns west takes strictly less than P. Otherwise the
position one period before the return is already east of the cut, so its
positive translate cannot be west. Accordingly, every earlier east entry
before a terminal crossing has a west return in this bounded window,
and the terminal crossing itself transports by +P to the next cut.

The lemmas are reduction tools for short candidate periods. The packet
does not rule out any additional periods by itself.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `PeriodCutHistogram` and its dependencies.

A displaced-cut crossing strictly inside an earlier returning eastern
flight copies an event strictly before that flight's launch, provided the
crossing lies in the translated time range. This is
`nested_cut_event_has_earlier_source`.
