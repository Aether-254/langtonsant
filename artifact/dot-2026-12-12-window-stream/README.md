# Stream the certified wide-window detector

`WideWindow.Online.seek s W M k fuel` checks times zero through fuel
with one trajectory simulation. It stores only the minimum and maximum
diagonal coordinate visited in each column of each of four rotated
views, not a full traversal list. Each observation queries only the
candidate strip's current columns and checks that the strip was initially
fresh. The finite-state board is the existing list implementation.

`query_eq_fast` proves exact agreement with the existing detector at
every time. `seek_exact` proves that a returned time is precisely the first
successful observation in budget. `seek_twelve` and `seek_thirteen` prove
soundness and completeness for eventual standard behavior with the
17/18-column parameters. A timeout is not evidence of a nonstandard orbit.

Run `bash check.sh <compiled-LEAN_PATH>` with the existing `WideWindow`
and `EnergyWindowVerified` packets compiled (with their dependencies).
