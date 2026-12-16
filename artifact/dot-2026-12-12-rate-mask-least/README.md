# First-hit stride and least physical period

Entry point `import ReturnLeast`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
Use `bash check.sh PATH` with **ReturnSearch**, **ReadTail**
(from the axial-period packet) and dependencies. No numerical search.

Let the direct global mask solver return `seek l = some (r,k)`.
Set q=l.length, L=2*half q, P=Lk, and s=`chosen l r`. The period
assertions here refer to **this returned seed**, not to an arbitrary
orbit realizing l.

* `matched`: for any natural j, Lj is an eventual read period iff k
  divides j, and likewise for an eventual translation. Thus the first
  positive length-M match really gives the least positive period among
  these strides. Reduce any competing stride index modulo k; a nonzero
  remainder would have matched earlier.
* `alignment`: if Q is the actual least positive read period, then
  **P=lcm(L,Q)**. By `root_spectrum`, Q is also the least positive
  translating period, even allowing any later start. This does not
  identify P with Q for an arbitrary repeated input list.
* `Primitive l` means q is the least positive period of its literal cyclic
  bit word. `Primitive.period` shows that the eventual record periods are
  exactly the multiples of q on any realization of this mask. A physical
  period restores the heading, so is even, and after wall saturation it
  is also a period of the recorded events (`Primitive.aligned` via
  `event_schedule`). The use of saturation does not assert that the
  initial enclosure is tight along a moving axis at time zero.
* Thus for primitive l, Q=P. `least` and `spectrum` say that the positive
  read and translating periods from zero or **any** eventual start
  are precisely the positive multiples of P. The pointwise equivalences
  also include the tautological zero shift.

This is a conditional result on a successful returned pair, not a claim
of occurrence of any particular mask or of any individual k.
