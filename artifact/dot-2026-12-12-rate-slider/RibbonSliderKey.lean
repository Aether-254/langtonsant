import RibbonSliderWave

/-!
# Checked inverse for the seven-tap binary row

The 104-bit mask is just a hint. The kernel reduces all 104
coefficient identities modulo two for multiplication by
X+X^14+X^15+X^47+X^48+X^57+X^58 in F₂[X]/(X^104−1).
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def key (i : Nat) := (0xf141a2918a29454a3fdf3d9e29 >>> (i%104))%2

def image (i : Nat) :=
  key (i+103)+key (i+90)+key (i+89)+key (i+57)+key (i+56)+key (i+47)+key (i+46)

theorem key_row : Row key := by
  intro i
  simp only [key,show (i+104)%104=i%104 by omega]

theorem inverse (i : Nat) (hi : i<104) :
    image i%2=if i=0 then 1 else 0 := by
  have hh : (List.range 104).all (fun j =>
      decide (image j%2=if j=0 then 1 else 0))=true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hi))

variable {f : Nat → Nat}

theorem spin (hf : Row f) (x d k : Nat) (hdk : d+k=104) :
    total (fun i => key i*f (x+i+d)) 104=
      total (fun j => key (j+k)*f (x+j)) 104 := by
  let w (j : Nat) := key (j+k)*f (x+j)
  have hw : Row w := by
    intro j
    unfold w
    rw [Nat.add_right_comm j 104 k,key_row _,←Nat.add_assoc,hf _]
  change _=total w 104
  rw [←hw.shift d]
  apply total_same
  intro i
  unfold w
  rw [show d+i+k=i+104 by omega,key_row _,show x+(d+i)=x+i+d by omega]

theorem apply_key (hf : Row f) (x : Nat) :
    total (fun i => key i*seven f (x+i)) 104=
      total (fun j => image j*f (x+j)) 104 := by
  simp only [seven,image,Nat.mul_add,Nat.add_mul,total_add]
  rw [spin hf x 1 103 (by decide),
    spin hf x 14 90 (by decide),
    spin hf x 15 89 (by decide),
    spin hf x 47 57 (by decide),
    spin hf x 48 56 (by decide),
    spin hf x 57 47 (by decide),
    spin hf x 58 46 (by decide)]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.key_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.inverse
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.spin
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.apply_key
