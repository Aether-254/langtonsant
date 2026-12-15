import RibbonLensCertificate

/-!
# The weighted four-tap identity

Applying the certificate to stencil observations recovers a
scaled adjacent sum of four slots, plus the same constant at
every starting phase.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

variable {f g : Nat → Nat}

theorem slide (hf : Row f) (x d k : Nat) (hdk : d+k=104) :
    total (fun i => weight i*f (x+i+d)) 104=
      total (fun j => weight (j+k)*f (x+j)) 104 := by
  let w (j : Nat) := weight (j+k)*f (x+j)
  have hw : Row w := by
    intro j
    unfold w
    rw [Nat.add_right_comm j 104 k,weight_row _,←Nat.add_assoc,hf _]
  change _=total w 104
  rw [←hw.shift d]
  apply total_same
  intro i
  unfold w
  rw [show d+i+k=i+104 by omega,weight_row _,show x+(d+i)=x+i+d by omega]

theorem push (hf : Row f) (x : Nat) :
    total (fun i => weight i*stencil f (x+i)) 104=
      total (fun j => spread j*f (x+j)) 104 := by
  simp only [stencil,spread,Nat.mul_add,Nat.add_mul,total_add]
  rw [slide hf x 14 90 (by decide),slide hf x 47 57 (by decide),
    slide hf x 57 47 (by decide)]

theorem first_four (f : Nat → Nat) (x : Nat) :
    total (fun i => (if i<4 then scale else 0)*f (x+i)) 104=scale*box f x := by
  rw [show 104=4+100 by rfl,split]
  have ht : total (fun i => (if 4+i<4 then scale else 0)*f (x+(4+i))) 100=0 := by
    have hh (i : Nat) : (if 4+i<4 then scale else 0)*f (x+(4+i))=0 := by
      rw [ite_eq_right (by omega : ¬4+i<4),Nat.zero_mul]
    rw [total_same hh,total_const,Nat.mul_zero]
  rw [ht,Nat.add_zero]
  simp [total,box,Nat.mul_add]

theorem convolve (hf : Row f) (x : Nat) :
    total (fun i => weight i*stencil f (x+i)) 104=
      4*bias*total f 104+scale*box f x := by
  rw [push hf]
  have he : total (fun j => spread j*f (x+j)) 104=
      total (fun j => 4*bias*f (x+j)+(if j<4 then scale else 0)*f (x+j)) 104 :=
    bounded (fun i hi => by rw [spread_ok i hi,Nat.add_mul])
  rw [he,total_add,first_four,total_mul,hf.shift x]

theorem kernel (hf : Row f) (hg : Row g)
    (he : ∀ i, stencil f i=stencil g i) (x : Nat) : box f x=box g x := by
  have hh := convolve hf x
  simp only [he] at hh
  rw [convolve hg,sum_stencil_eq hf hg he] at hh
  exact Nat.eq_of_mul_eq_mul_left scale_pos (Nat.add_left_cancel hh.symm)

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.slide
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.push
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.first_four
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.convolve
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.kernel
