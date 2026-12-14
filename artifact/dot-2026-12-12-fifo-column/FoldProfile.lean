import FoldOrbit

/-!
# Traffic through a full orbit of the column map

The complete orbit has exactly the physical east mass. At least one
of its members passes the low-traffic quota, even if the initial
successful list did not.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def columnMass (P : Nat) (l : List Int) : Nat → Nat
  | 0 => 0
  | n+1 => columnMass P l n+((climb P l n).length+1)

variable {s : State} {v : Point} {T P k e : Nat} {X Y : Int} {l : List Int} {c : Mark}

theorem Emits.count (h : Emits s X c) : ∃ N, ∀ n, N≤n → eastCount s n X=c.2.length+1 := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro n hn
  have hu := congrArg List.length (hN n hn)
  rw [heights,List.length_map,List.length_map,List.length_cons] at hu
  exact hu

theorem Panel.at_count (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hy : Y≤X+v.1) (he : Emits s Y c) : eastCount s (e+1+P) Y=c.2.length+1 := by
  obtain ⟨N,hN⟩ := he.count
  have hh := hN (e+1+P+N) (by omega)
  rw [eastCount,h.closed_entries hl hy (by omega)] at hh
  exact hh

theorem Panel.column_mass (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (hc : Emits s X (Y,l)) (hk : k≤v.1.toNat) :
    ledger s X (e+1+P) k=columnMass P l k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := h.emit_climb hw hc k
    rw [ledger,columnMass,ih (by omega),h.at_count hl (by omega) he]

private theorem prepare (ht : test v P l=true) :
    ∃ X Y, Panel (seed P l) 0 P v X ∧
      (∀ p : Point, X≤p.1 → (seed P l).board p=false) ∧ Emits (seed P l) X (Y,l) := by
  have hu := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from (test_positive ht).1)
    (Int.natCast_nonneg (P+1))
  rw [Int.mul_one] at hu
  have hd : (P:Int)<((P+1:Nat):Int)*v.1 := by omega
  exact ⟨_,_,test_panel ht hd,fun p hp => seed_white _ _ p (by omega),
    test_emits ht (Int.le_of_lt hd)⟩

theorem test_column_mass (ht : test v P l=true) :
    4*columnMass P l v.1.toNat=P+2*v.1.toNat := by
  obtain ⟨X,Y,h,hw,hc⟩ := prepare ht
  obtain ⟨e,hl⟩ := h.last
  rw [←h.column_mass hl hw hc (Nat.le_refl _),h.ledger_mass hl]

theorem test_accepted_phase (ht : test v P l=true) :
    ∃ i, i<v.1.toNat ∧ accepts v P (climb P l i)=true := by
  obtain ⟨X,Y,h,hw,hc⟩ := prepare ht
  obtain ⟨Z,hz,hz',_,hmax⟩ := h.choose
  let i := (Z-X).toNat
  have hi : X+i=Z := by dsimp [i];omega
  have hh := h.emit_climb hw hc i
  rw [hi] at hh
  obtain ⟨N,hN⟩ := hh.count
  have hu := hmax N
  rw [hN N (Nat.le_refl _)] at hu
  exact ⟨i,by dsimp [i];omega,accepts_iff.mpr
    ⟨bound_of_count h.advance hu,(test_climb ht i).1⟩⟩

theorem climb_add (P : Nat) (l : List Int) (i j : Nat) :
    climb P l (i+j)=climb P (climb P l i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,climb,ih];rfl

theorem winding_add (P : Nat) (l : List Int) (i j : Nat) :
    winding P l (i+j)=winding P l i+winding P (climb P l i) j := by
  induction j with
  | zero => rw [Nat.add_zero,winding.eq_1,Int.add_zero]
  | succ j ih => rw [←Nat.add_assoc,winding,ih,climb_add,Int.add_assoc];rfl

#print axioms Panel.column_mass
#print axioms test_column_mass
#print axioms test_accepted_phase
#print axioms climb_add
#print axioms winding_add

end LangtonsAnt.FreshPieces.Fold
