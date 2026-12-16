import TipCode

/-!
# A repeated triangular word supplies the entire shifted guard
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

def slice (s : State) (X Y : Int) (a : Nat × Nat) := s.board (X-a.1,Y+a.2)

def number (s : State) (Y : Int) := ((s.pos.2-Y).toNat-1)/2

def key (m : Nat) (s : State) (X Y : Int) :=
  pack (slice s X Y) (triangle m) + number s Y * 2^area m

def cap (m : Nat) := (m+1)/2 * 2^area m

variable {m : Nat} {s t : State} {X Y Z W : Int}

theorem pack_limit : pack (slice s X Y) (triangle m)<2^area m := by
  rw [←length_triangle];apply pack_lt

private theorem lag (h : Interval m false s X Y) (hm : 0<m) :
    s.pos.1=X ∧ 0<s.pos.2-Y ∧ s.pos.2-Y≤m ∧ (s.pos.2-Y)%2=↑(m%2) := by
  obtain ⟨d,hd,hp⟩ := h.lag hm
  simp only [allowed,launchPoint,Bool.false_eq_true,ite_false] at hd hp
  rw [hp]
  dsimp only
  omega

theorem key_lt (h : Interval m false s X Y) (hm : 0<m) : key m s X Y<cap m := by
  have hb := lag h hm
  have ha : number s Y+1≤(m+1)/2 := by unfold number;omega
  have ht := Nat.mul_le_mul_right (2^area m) ha
  rw [Nat.succ_mul] at ht
  unfold key cap
  have he := pack_limit (s:=s) (X:=X) (Y:=Y) (m:=m)
  omega

private theorem unpack (he : key m s X Y=key m t Z W) :
    number s Y=number t W ∧ ∀ i j : Nat, 0<i → i+j≤m →
      s.board (X-i,Y+j)=t.board (Z-i,W+j) := by
  have hh := congrArg (· / 2^area m) he
  have hv := congrArg (· % 2^area m) he
  have ht : 0<2^area m := Nat.two_pow_pos _
  simp only [key,Nat.add_mul_div_right _ _ ht,Nat.div_eq_of_lt pack_limit,Nat.zero_add] at hh
  simp only [key,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt pack_limit] at hv
  exact ⟨hh,fun i j hi hj => pack_unique hv (i,j) (inside hi hj)⟩

/-- Strictly south of the old corner is still white: the next southern
launch certifies it and no intervening read has touched such a cell. -/
theorem outside (h : Interval m false s X Y) (p : Point) (hp : X≤p.1 ∨ p.2<Y) :
    s.board p=false := by
  rcases hp with hx|hy
  · exact h.white p hx
  have no (n : Nat) (hn : n≤delay m) : (run s n).board p=s.board p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hm := (h.inside n hn).2
      have hh : p≠(run s n).pos := by intro e;rw [←e] at hm;omega
      rw [run_succ]
      change flip (run s n).board (run s n).pos p=_
      rw [flip,ite_eq_right hh,ih (by omega)]
  rw [←no (delay m) (Nat.le_refl _)]
  exact h.after.white p (show p.2≤Y-1 by omega)

theorem restart (hs : Interval m false s X Y) (ht : Interval m false t Z W)
    (hm : 0<m) (he : key m s X Y=key m t Z W) :
    AgreesBelow (W-Z+m) (rotateState .east t)
      (translate (W-Y,X-Z) (rotateState .east s)) := by
  obtain ⟨hd,hb⟩ := unpack he
  have h₁ := lag hs hm
  have h₂ := lag ht hm
  unfold number at hd
  constructor
  · simp only [rotateState,rotatePoint,translate,addPoint,Prod.mk.injEq]
    omega
  · exact congrArg (rotateDir .east) (ht.heading.trans hs.heading.symm)
  intro p hp
  simp only [weight,rotateState,rotatePoint,inverseRotation,translate,subPoint] at hp ⊢
  by_cases hw : Z≤ -p.2 ∨ p.1<W
  · rw [outside ht _ hw,outside hs _ (by dsimp only;omega)]
  let i := (Z+p.2).toNat
  let j := (p.1-W).toNat
  have hi : 0<i := by unfold i;omega
  have hj : i+j≤m := by unfold i j;omega
  have hx := (hb i j hi hj).symm
  rw [show Z-↑i= -p.2 by unfold i;omega,
      show W+↑j=p.1 by unfold j;omega,
      show X-↑i= -(p.2-(X-Z)) by unfold i;omega,
      show Y+↑j=p.1-(W-Y) by unfold j;omega] at hx
  exact hx

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.key_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.outside
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.restart
