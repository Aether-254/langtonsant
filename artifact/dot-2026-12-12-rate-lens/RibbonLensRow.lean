import RibbonSpectrum

/-!
# Finite cyclic sums for four-tap tomography

A row is an arbitrary map Nat → Nat with period 104. The
observation stencil has one tap in each of the four residue
classes modulo four.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def Row (f : Nat → Nat) := ∀ i, f (i+104)=f i

def stencil (f : Nat → Nat) (x : Nat) := f x+f (x+14)+f (x+47)+f (x+57)
def box (f : Nat → Nat) (x : Nat) := f x+f (x+1)+f (x+2)+f (x+3)

theorem split (f : Nat → Nat) (n m : Nat) :
    total f (n+m)=total f n+total (fun i => f (n+i)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,total,ih,total,Nat.add_assoc]

theorem bounded {f g : Nat → Nat} {n : Nat} (h : ∀ i<n, f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

variable {f g : Nat → Nat}

theorem Row.mod (h : Row f) (i : Nat) : f i=f (i%104) := by
  have hx := lag_mul h (i%104) (i/104)
  rwa [Nat.mod_add_div] at hx

theorem Row.shift (h : Row f) (k : Nat) :
    total (fun i => f (k+i)) 104=total f 104 := by
  have he := split f k 104
  have hx : total (fun i => f (104+i)) k=total f k :=
    total_same (fun i => by rw [Nat.add_comm,h i]) _
  rw [Nat.add_comm k 104,split,hx] at he
  omega

theorem Row.rotate (h : Row f) (k : Nat) :
    total (fun i => f (i+k)) 104=total f 104 :=
  (total_same (fun i => congrArg f (Nat.add_comm i k)) 104).trans (h.shift k)

theorem sum_stencil (h : Row f) : total (stencil f) 104=4*total f 104 := by
  unfold stencil
  rw [total_add,total_add,total_add,h.rotate,h.rotate,h.rotate]
  omega

theorem sum_stencil_eq (hf : Row f) (hg : Row g)
    (he : ∀ i, stencil f i=stencil g i) : total f 104=total g 104 := by
  have hh := total_same he 104
  rw [sum_stencil hf,sum_stencil hg] at hh
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.split
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.bounded
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Row.mod
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Row.shift
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.sum_stencil
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.sum_stencil_eq
