import RibbonLensCard

/-!
# Inverting the stencil and telescoping the four boxes

The numeric convolution is used only once per residue. Two
104-entry arrays cache the stencil values and their images.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def table (f : Nat → Nat) := Array.ofFn (fun i : Fin 104 => f i.val)

def readTable (a : Array Nat) (i : Nat) := (a[i%104]?).getD 0

def infer (a : Array Nat) (A x : Nat) :=
  (total (fun i => weight i*readTable a (x+i)) 104-4*bias*A)/scale

def boxes (n : Nat) (e : Card) :=
  let taps := table (tap n e)
  table (infer taps (mass n e))

def side (a : Array Nat) (r k : Nat) :=
  total (fun i => readTable a (r+4*i)) k

theorem table_row {f : Nat → Nat} (h : Row f) (i : Nat) :
    readTable (table f) i=f i := by
  simp only [readTable,table,Array.getElem?_ofFn,dite_eq_left (Nat.mod_lt i (by decide : 0<104))]
  exact (h.mod i).symm

theorem stencil_row {f : Nat → Nat} (h : Row f) :
    Row (stencil f) := by
  intro i
  simp only [stencil,Nat.add_right_comm i 104,h _]

theorem box_row {f : Nat → Nat} (h : Row f) :
    Row (box f) := by
  intro i
  simp only [box,Nat.add_right_comm i 104,h _]

theorem infer_table {f : Nat → Nat} (h : Row f) (x : Nat) :
    infer (table (stencil f)) (total f 104) x=box f x := by
  simp only [infer,table_row (stencil_row h),convolve h,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ scale_pos]

variable {n : Nat} (f : Nat → Bool)

theorem boxes_card (hn : n≤104) (x : Nat) :
    readTable (boxes n (card f n)) x=box (hist f n) x := by
  have hx : infer (table (stencil (hist f n))) (count f 0 n)=box (hist f n) := by
    rw [←hist_sum f n]
    exact funext (infer_table (row_hist f n))
  unfold boxes
  rw [funext (tap_card f hn),mass_card f hn]
  dsimp only
  rw [hx,table_row (box_row (row_hist f n))]

theorem telescope (hn : n≤104) (r k : Nat) :
    side (boxes n (card f n)) (r+1) k+hist f n r=
    side (boxes n (card f n)) r k+hist f n (r+4*k) := by
  induction k with
  | zero => simp [side,total]
  | succ k ih =>
    unfold side at ih ⊢
    rw [total,total,boxes_card f hn,boxes_card f hn,Nat.add_right_comm r 1]
    simp only [box,Nat.add_assoc,Nat.mul_succ,Nat.reduceAdd] at ih ⊢
    omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.table_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.stencil_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.box_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.infer_table
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.boxes_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.telescope
