# Standard highway from overlapping aligned read windows

Import `ReadWindows` on Lean 4.36.0 with prebuilt `SingleFlipReduction`
and transitive prerequisites on LEAN_PATH. This module uses neither a
finite-support assumption nor a numerical clock certificate.

`LangtonsAnt.ReadWindows.from_windows` assumes that for every k≥K,
the 104 reads starting at U+104k+phase agree with the standard word
starting at relative phase, where 0≤phase≤104. It proves a signed
diagonal standard highway starting at U+104(K+1).
In particular a phase-95 window assumption for every k≥28 leads to
a standard highway at U+104·29. The theorem is only a terminal
adapter; it does not derive the window assumption from a record pulse.
