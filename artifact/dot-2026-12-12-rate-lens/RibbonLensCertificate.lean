import RibbonLensRow

/-!
# A compact cyclic Bézout certificate

The 104 little-endian slots below have 46 bits each. Subtracting
2^45 from every slot yields the signed coefficients C in

  (1+X^14+X^47+X^57) C = D (1+X+X²+X³)  mod (X^104−1).

We keep that bias throughout so that the entire verification
uses natural numbers. Coefficients are hints; each one of the
104 convolution equations is reduced in the kernel.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def scale := 66887536825047
def bias := 35184372088832

private def slots : Nat :=
  0x800000000002000000000008000000000015194e7d4be556998cf674cd82274fe09546402dad2e1e8d45ed9a5df83d02f518de6d6eebc269cb4f19176fd914b0e40909fd9ec9455da2f68bcf324e7553fbe287ebee54e1532f6338c98bf19682c542e8f2f2454f1a82eb2a9da6dbc570caeaac74b120d3cada856a0c84d4d9e630292d33da81cfd248049a1c975cc42adf4367990deb8838a054ce61e167d75d0686911398da8e19d7e24f0418ce0ab59840574d06b2c5295931c222a7b5b199cb9a80fa99ae7e0350dedd2163fbde7b0775a4287a7e70498f653b2096917d3d1d523cdf292f76a14c2b2ffe8cb73882f1ca1bc7be0692a42ede90f2798eb6a4a7ec06f1c7730859db95f371643fde1e71a327839fed736a760f2cd6dbd1858cacb3710208a2c0884158ac9dcd2bcc36e33800d827327d239fdd5daa66c0b4844a129d503799b6792576ead1f2a5ac5cf08a6d0a362ca236582692d2695c21d8d67d6938692933d0ff921652f393e1a95753c89f784a265cd90c9849ced9882b6a8abd0dbc4b7a29d932e91f415579973b8cd5e1afa9bdacd14433937c8461aa0ccf62ba3787bf50c06913b60041f51d42153c15f48796316afe6edaff016b48db957c465bc1644dc87e88469841b3b72bd9bb24c4f5d7e713c25cdb5150be4e7ed4c24411327db0298aa86e5991f61385bbd76acb6a3be8ef712d02440d18d570df9333cce82de12d595e11eb9cddf7bc48199dadfa15dcd065418fe91509a1913dd35fd3e164355b7e7abc17fe25ef196cde794cd1bc1027592ed9ee3b4aa308b83223973b54635e38fd29bd307161aa36774bfefb

def weight (i : Nat) := (slots >>> (46*(i%104)))%2^46

def spread (i : Nat) := weight i+weight (i+90)+weight (i+57)+weight (i+47)

theorem weight_row : Row weight := by
  intro i
  simp only [weight,show (i+104)%104=i%104 by omega]

theorem spread_ok (i : Nat) (hi : i<104) :
    spread i=4*bias+(if i<4 then scale else 0) := by
  have hc : (List.range 104).all (fun j =>
      decide (spread j=4*bias+(if j<4 then scale else 0)))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr hi))

theorem scale_pos : 0<scale := by decide

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.weight_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.spread_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.scale_pos
