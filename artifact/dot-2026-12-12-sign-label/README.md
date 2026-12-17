# Fixed phases and headings in complete crossing grids

Import `SignTraceLabels`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTraceLace` and dependencies. All six modules are
rebuilt and the audit compared. Verify via `sha256sum -c SHA256SUMS.txt`.

## Quantifiers

Assume the Lace grids for a fixed D and P>0. The label of a return
(i,j) comprises the two endpoint phases i mod P and j mod P and
both incoming headings. `phase_grid` obtains

    ∃ leftLabel rightLabel, ∀ A H G k, ∃ M, ∀ T B, ∃ n≥B, ∃ xs ys, ...

with a complete k-by-k grid as in Lace and all starts ≥T. Every member
of xs has leftLabel, every member of ys has rightLabel. The two labels
are fixed **before** any margins or sizes are given. The width M
precedes both time cutoffs. No claim that the two labels agree, or that
they differ. Starts within a side need not be sorted.

Each tag has a sink start, source end, equal axes and phase agreement
modulo every common divisor of P and 4. For k>0 these are actual tags,
not merely abstract admissible ones. The selected starts can all be
positive even when T=0. For every selected return **exactly one** of
the two adjacent pairs of sites agrees: the preceding sites if incoming
headings agree, and the following sites if they differ (`Twin`).
This choice is common to the whole side. The adjacent agreement
need not itself be between consecutive visits.

`labeled` supplies the result with finite active source supply, positive
Stable P and infinite active supply in every actual read limit.
`nonstandard` instead takes the separate supplied-limit implication
explicitly at P=104. No numerical classifier is imported.

## Selection and widths

The proof works with any coloring of individual time pairs into a
fixed finite list of q labels. For each j request j·q+1 pairs on each
side with A=H=G=j. Select j+1 of a common color on each side and
pigeonhole the color pair cofinally in time. Pigeonhole a second time
over j. This fixes the ordered color pair while j still ranges over a
cofinal set. The tag roster used here has q=(4P)² entries; it is not
claimed minimal.

`Lasting.scales` provides arbitrary large side sizes j+1 with prescribed
margins A,H,G and width M=stage(D,q,j)+j−G ≤
(2·((j+1)q)+j+1)D+j+1. Reducing the right-end separation G from j
is accompanied by widening M to keep the second window at the
same start. Truncating gives any exact size k, with M fixed before
the time cutoffs, but the linear width bound here is for the cofinal
sizes j+1, not a uniform effective bound for every requested k.
