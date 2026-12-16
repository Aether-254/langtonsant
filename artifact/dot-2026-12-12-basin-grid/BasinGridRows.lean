import BasinGridSlab

/-!
# Saturating the transverse rows

A true quarter turn puts the receding side on the east. For all
sufficiently low signed levels, the row is therefore another complete
interval of length eight. This forces the stride-eight decrease in
column bottoms to be *exactly* eight.
-/
namespace LangtonsAnt.Basin.Grid

def roll (q : Bool) : Direction := if q then .east else .west

variable {s : State} {A B x y z : Int} {q : Bool} {b : Int → Int}

theorem row_frame : Seen (rotateState (roll q) s) (-y) (sign q x) ↔ At s q x y := by
  simp only [At,Seen,rotate_run]
  cases q <;> apply exists_congr <;> intro t <;>
    simp [sign,roll,rotateState,rotatePoint,Prod.ext_iff] <;> omega

theorem Drops.arbitrarily_low (hd : Drops A b) (Y : Int) : ∃ x, A≤x ∧ b x≤Y := by
  have aux (n : Nat) : b (A+8*n)≤b A-8*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hd (A+8*n) (by omega)
      rw [show A+8*(n.succ:Int)=A+8*n+8 by omega]
      omega
  exact ⟨A+8*(b A-Y).toNat,by omega,by have := aux (b A-Y).toNat;omega⟩

theorem Slabs.row_escape (h : Slabs s q A b) (hd : Drops A b) :
    East (rotateState (roll q) s) := by
  intro z
  obtain ⟨x,hx,hy⟩ := hd.arbitrarily_low (-z)
  have hu := (h.tiles x hx (b x)).mpr (by omega)
  obtain ⟨i,hi⟩ := row_frame.mpr hu
  exact ⟨i,by rw [hi];dsimp;omega⟩

theorem Slabs.rows (h : Slabs s q A b) (hd : Drops A b) (hn : Narrow s)
    (o : Oct.Checked) (hf : FiniteSupport s.board) :
    ∃ Y, ∀ y : Int, y≤Y → Tile (fun x => At s q x y) := by
  obtain ⟨C,_,hc⟩ := (hn.rotate (roll q)).complete o
    (finiteSupport_rotate hf _) (h.row_escape hd)
  refine ⟨-C,?_⟩
  intro y hy
  obtain ⟨z,hz⟩ := hc (-y) (by omega)
  refine ⟨if q then -z-7 else z,?_⟩
  intro x
  dsimp only
  rw [←row_frame,hz]
  cases q <;> simp [sign] <;> omega

theorem Slabs.separation (h : Slabs s q A b) (hd : Drops A b) (hx : A≤x)
    (hz : x+8≤z) : b z≤b x-8 := by
  suffices aux : ∀ n : Nat, b (x+8+n)≤b x-8 by
    have hh := aux (z-(x+8)).toNat
    rwa [show x+8+(z-(x+8)).toNat=z by omega] at hh
  intro n
  induction n with
  | zero => simpa using hd x hx
  | succ n ih =>
    have := h.near (x+8+n) (by omega)
    have := h.apart x (x+8+n+1) hx (by omega)
    rw [show x+8+(n.succ:Int)=x+8+n+1 by omega]
    omega

theorem Slabs.exact_step (h : Slabs s q A b) (hd : Drops A b) (hx : A≤x)
    (hr : Tile (fun z => At s q z (b x-1))) : b (x+8)=b x-8 := by
  have ha := hd x hx
  have hm : ∃ j : Nat, j≤8 ∧ At s q (x+j) (b x-1) := by
    apply Classical.byContradiction
    intro hno
    have hp (j : Nat) (hj : j≤8) : b x≤b (x+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have := ih (by omega)
        have := h.near (x+j) (by omega)
        have miss : ¬At s q (x+j.succ) (b x-1) := fun he => hno ⟨_,hj,he⟩
        rw [h.tiles _ (by omega),show x+(j.succ:Int)=x+j+1 by omega] at miss
        rw [show x+(j.succ:Int)=x+j+1 by omega]
        omega
    have : b x≤b (x+8) := hp 8 (by decide)
    omega
  obtain ⟨j,hj,hh⟩ := hm
  obtain ⟨z,hz⟩ := hr
  have := (hz _).mp hh
  have hx' : ¬At s q x (b x-1) := by rw [h.tiles x hx];omega
  have h0 : ¬(z≤x ∧ x≤z+7) := fun he => hx' ((hz _).mpr he)
  have h1 : At s q (x+8) (b x-1) := (hz _).mpr (by omega)
  rw [h.tiles _ (by omega)] at h1
  omega

theorem Slabs.equality (h : Slabs s q A b) (hd : Drops A b) (hn : Narrow s)
    (o : Oct.Checked) (hf : FiniteSupport s.board) :
    ∃ X, A≤X ∧ ∀ x, X≤x → b (x+8)=b x-8 := by
  obtain ⟨Y,hy⟩ := h.rows hd hn o hf
  obtain ⟨c,hc,hb⟩ := hd.arbitrarily_low Y
  refine ⟨c+8,by omega,?_⟩
  intro x hx
  have := h.separation hd hc hx
  exact h.exact_step hd (by omega) (hy _ (by omega))

end LangtonsAnt.Basin.Grid
