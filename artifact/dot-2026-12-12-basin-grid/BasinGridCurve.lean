import BasinGridRows

/-!
# At most thirteen transverse units

On the receding side, the signed lower rim x+b(x) is eight-periodic
and increases by at most one in a single step. Two residues up to
six apart therefore differ by at most six in the forward direction.
Seven apart is one step backwards, also at most six by overlap.
The upper rim lies exactly seven above the lower rim.
-/
namespace LangtonsAnt.Basin.Grid

def edge (b : Int → Int) (x : Int) := x+b x

structure Bends (X : Int) (v : Int → Int) : Prop where
  repeat8 : ∀ x, X≤x → v (x+8)=v x
  climb : ∀ x, X≤x → v (x+1)≤v x+1
  back : ∀ x, X≤x → v x≤v (x+1)+6

variable {s : State} {A X x y z : Int} {q : Bool} {b v : Int → Int}

theorem Slabs.bend (h : Slabs s q A b) (hd : Drops A b) (hX : A≤X)
    (he : ∀ x, X≤x → b (x+8)=b x-8) : Bends X (edge b) := by
  constructor
  · intro x hx
    unfold edge
    rw [he x hx]
    omega
  · intro x hx
    have := h.separation hd (by omega : A≤x) (by omega : x+8≤x+1+8)
    have := he (x+1) (by omega)
    unfold edge;omega
  · intro x hx
    have := h.near x (by omega)
    unfold edge;omega

theorem Bends.laps (h : Bends X v) (hx : X≤x) (n : Nat) :
    v (x+8*n)=v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x+8*(n.succ:Int)=x+8*n+8 by omega,h.repeat8 _ (by omega),ih]

theorem Bends.up (h : Bends X v) (hx : X≤x) (n : Nat) :
    v (x+n)≤v x+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.climb (x+n) (by omega)
    rw [show x+(n.succ:Int)=x+n+1 by omega]
    omega

theorem Bends.span (h : Bends X v) (hx : X≤x) (hz : X≤z) : v z≤v x+6 := by
  let k := (x-z).toNat
  let d := (z+8*k-x).toNat
  let r := d%8
  have hr : r<8 := Nat.mod_lt d (by decide)
  have eq : z+8*k=x+r+8*(d/8:Nat) := by unfold r d k;omega
  have he : v z=v (x+r) := by
    rw [←h.laps hz k,eq,h.laps (by omega : X≤x+r)]
  rw [he]
  by_cases h6 : r≤6
  · have := h.up hx r;omega
  have := h.back (x+r) (by omega)
  rw [show x+r+1=x+8 by omega,h.repeat8 _ hx] at this
  exact this

theorem Bends.band (h : Bends X v) : ∃ B, ∀ x, X≤x → B≤v x ∧ v x≤B+6 := by
  let P := fun n : Nat => ∃ z, X≤z ∧ v z-v X+6=n
  obtain ⟨n,⟨z,hz,he⟩,hn⟩ := exists_first_nat P ⟨6,X,Int.le_refl _,by omega⟩
  refine ⟨v z,?_⟩
  intro x hx
  refine ⟨?_,h.span hz hx⟩
  have := h.span hx (Int.le_refl X)
  by_cases hh : v z≤v x
  · exact hh
  exact False.elim (hn (v x-v X+6).toNat (by omega) ⟨x,hx,by omega⟩)

theorem Slabs.straight (h : Slabs s q A b) (hd : Drops A b) (hn : Narrow s)
    (o : Oct.Checked) (hf : FiniteSupport s.board) :
    ∃ X B, A≤X ∧ ∀ x y, X≤x → At s q x y → B≤x+y ∧ x+y≤B+13 := by
  obtain ⟨X,hX,he⟩ := h.equality hd hn o hf
  obtain ⟨B,hB⟩ := (h.bend hd hX he).band
  refine ⟨X,B,hX,?_⟩
  intro x y hx hy
  have := (h.tiles x (by omega) y).mp hy
  have hh := hB x hx
  unfold edge at hh;omega

end LangtonsAnt.Basin.Grid
