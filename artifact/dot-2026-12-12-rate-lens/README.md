# Record panels from phase-indexed Hamming scores

Import `RibbonLens`; namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens`.
These results need `RibbonSpectrum`, **not** a numerical Routes or
Plans certificate. The phase-94 pulse is marked at 0,14,47,57
modulo 104. A score at phase p measures all n Hamming mismatches
against pulse(p+i); 100 scores are not 100 individual bit probes.

## Exact kernel

For any binary word f, let A be its true count and h(r) its
histogram of true indices by residue modulo 104. At phase p, put
x = −p mod 104. The score is

    E(p) = marks(p,n) + A − 2(h(x)+h(x+14)+h(x+47)+h(x+57)).

The complete sum is 4n+96A. For two words of the **same length**,
`full_iff` says equality of all 104 scores is equivalent to the
histogram difference having period four with sum zero on 0..3.
No ordering within a residue can be recovered in general.

The cyclic Bézout identity in `RibbonLensCertificate` uses
D=66887536825047. Slots store signed coefficients of C shifted by
2^45. They can be regenerated as follows (SymPy is optional and
not part of verification).

```python
import sympy as s
x = s.symbols('x')
a, b, d = s.gcdex(1+x**14+x**47+x**57, x**104-1, x)
D, C = s.Poly(a, x).clear_denoms()
print(hex(sum((int(C.nth(i))+2**45) << (46*i) for i in range(104))))
```

Lean checks all 104 convolution equations in the kernel. No
polynomial algebra system is trusted.

## Specific shorter score prefixes

* `prefix101`: phases **0..100** suffice at every length. Each
  class modulo four sums to n+24A; the prefix contains all of
  class zero and misses only one value in each other class.
* `prefix100`: for n ≤ 520, phases **0..99** already suffice by
  integrality and the bound on omitted scores. Neither result
  asserts minimality or that arbitrary subsets work.
* `arbitrary101`: the first 100 scores determine all bits of an
  arbitrary word of length n ≤ 101. `collision` gives two distinct
  length-102 words sharing even all 104 scores. These words have
  true indices precisely 0 and 1 modulo four, respectively.
* `panel_eq` and `panel_iff`: for n ≤ 104 and any starting time,
  the first 100 scores of a physical record panel determine every
  bit, even among arbitrary binary candidates. The only physical
  premise is `InkRectangle` for the **reference** trajectory. A bit
  at tick t means its departure expands the historical rectangle.
  `missing` proves that among t,t+4,t+8,t+12 there is always a zero.
  This eliminates the histogram ambiguity. No claim of read-color,
  direction or board reconstruction is made.

Run `./check.sh` with the search path for `RibbonSpectrum` and
its imports. Each module is rebuilt and audited in a fresh directory.
