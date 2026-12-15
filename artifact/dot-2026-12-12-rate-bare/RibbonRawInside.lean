import RibbonRawStart

/-!
# Locating the perpendicular opening inside every long hop

The hop endpoints are measured in departures. For each long hop one
earlier positive mark on that axis is guaranteed. For A the hop has
length at most 90 and contains a B opening. For B the bound is 94
and an A opening is inside.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

def cropped (f : Nat → Prop) (i : Nat) := f i ∧ panelBase i=true

variable {s : State} {a b c d : Int} {t i l r j k : Nat} {f : Nat → Prop} {z : Bool}

theorem Hop.complete (h : Hop (cropped f) l r) : Hop f l r := by
  refine ⟨h.lt,h.span,h.parity,h.left.1,h.right.1,?_⟩
  intro i hi hj hp hh
  have hl := h.left.2
  have hr := h.right.2
  apply h.clear i hi hj hp
  refine ⟨hh,?_⟩
  simp only [panelBase,decide_eq_true_eq] at hl hr ⊢
  omega

structure Interior (f : Nat → Prop) (l r k : Nat) : Prop where
  prev : ∃ p<l, f p ∧ p%2=l%2
  clock_lt : l≤clock 0 k
  clock_odd : (clock 0 k-l)%2=1
  fits : clock 0 k+gap (kind k)+4≤r
  length : r-l≤gap (kind k)+80

private theorem interiorA (h : Patch f) (hr : Hop (cropped f) l r) (hl : 74<r-l)
    (hp : l%2=0) :
    ∃ k<8, Interior f l r k := by
  have ha := hr.left.2
  have hb := hr.right.2
  have hc := hr.parity
  have hh := hr.complete
  rw [panelBase,decide_eq_true_eq] at ha hb
  have h₁ := hb.1
  have h₂ : 47≤l ∨ l%2=0 := ha.2.symm
  clear ha hb hr
  let j := l/104
  have hu : 104*j≤l ∧ l<104*(j+1) := by unfold j;omega
  have hs : 104*j+14≤l := by
    by_cases ht : 104*j+14≤l
    · exact ht
    exact (hh.clear (104*j+14) (by omega) (by omega) (by omega)
      (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))).elim
  have he : r≤104*(j+1) := by
    by_cases ht : r≤104*(j+1)
    · exact ht
    exact (hh.clear (104*(j+1)) (by omega) (by omega) (by omega)
      (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))).elim
  clear hc h₂ hh
  refine ⟨2*j+1,by omega,⟨104*j,by omega,
    h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),by omega⟩,?_,?_,?_,?_⟩
  all_goals clear h hu
  all_goals simp only [clock,gap,kind,decide_eq_true_eq,ite_eq_right (show ¬(2*j+1)%2=0 by omega)]
  all_goals omega

private theorem interiorB (h : Patch f) (hr : Hop (cropped f) l r) (hl : 74<r-l)
    (hp : ¬l%2=0) :
    ∃ k<8, Interior f l r k := by
  have ha := hr.left.2
  have hb := hr.right.2
  have hc := hr.parity
  have hh := hr.complete
  rw [panelBase,decide_eq_true_eq] at ha hb
  have h₁ := hb.1
  have h₂ : 47≤l ∨ l%2=0 := ha.2.symm
  clear ha hb hr
  let j := (l-47)/104
  have hu : 47+104*j≤l ∧ l<47+104*(j+1) := by unfold j;omega
  have hs : 57+104*j≤l := by
    by_cases ht : 57+104*j≤l
    · exact ht
    exact (hh.clear (57+104*j) (by omega) (by omega) (by omega)
      (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))).elim
  have he : r≤47+104*(j+1) := by
    by_cases ht : r≤47+104*(j+1)
    · exact ht
    exact (hh.clear (47+104*(j+1)) (by omega) (by omega) (by omega)
      (h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega))).elim
  clear hc h₂ hh
  refine ⟨2*j+2,by omega,⟨47+104*j,by omega,
    h.mark (by rw [panelBase,decide_eq_true_eq];omega) (by unfold beat;omega),by omega⟩,?_,?_,?_,?_⟩
  all_goals clear h hu
  all_goals simp only [clock,gap,kind,decide_eq_true_eq,ite_eq_left (show (2*j+2)%2=0 by omega)]
  all_goals omega

theorem Patch.interior (h : Patch f) (hr : Hop (cropped f) l r) (hl : 74<r-l) :
    ∃ k<8, Interior f l r k := by
  by_cases hp : l%2=0
  · exact interiorA h hr hl hp
  exact interiorB h hr hl hp

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Hop.complete
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Patch.interior
