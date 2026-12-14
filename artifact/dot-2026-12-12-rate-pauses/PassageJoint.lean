import PassageAnchor

/-!
# Joint traffic including the cost of switching sides

If both sides are extended, the head not only reaches each one but
must return from one of the two extremal observations. This yields
a second debit, at least the smaller of the two complete approaches.
No separation of the time window into disjoint excursions is needed.
-/
namespace LangtonsAnt.FinitePassage.Span

def approach (r d : Nat) : Nat := if r=0 then 0 else d

theorem one_clock {s : State} {b : Int} (h : FreshSide s (b+1)) (i : Nat) :
    let r := ((run s i).pos.1-b).toNat
    4*bill r + 2*approach r (b-s.pos.1).toNat ≤ i+1+2*r := by
  dsimp only
  by_cases hr : b<(run s i).pos.1
  · obtain ⟨xs,hx,ha,hb⟩ := anchored h (Nat.le_refl i) hr
    have ht := clipped_flux (s:=s) i hx ha
    have h0 := h.west
    unfold reach at ht
    unfold approach
    split at ht <;> split <;> omega
  rw [show ((run s i).pos.1-b).toNat=0 by omega]
  simp [bill,FreshPieces.due,approach]

/-- The traffic condition with both observations in the given
horizon. Use the horizontal coordinate in the original frame. -/
theorem joint_clock {s : State} {a b : Int} {i j N : Nat}
    (he : FreshSide s (b+1)) (hw : FreshSide (rotateState .south s) (-a+1))
    (hi : i≤N) (hj : j≤N) :
    let r := ((run s i).pos.1-b).toNat
    let l := (a-(run s j).pos.1).toNat
    let e := approach r (b-s.pos.1).toNat
    let w := approach l (s.pos.1-a).toNat
    4*(bill r+bill l)+2*(e+w)+2*min (r+e) (l+w) ≤ N+1+2*(r+l) := by
  dsimp only
  have h₁ := he.west
  have h₂ : -s.pos.1< -a+1 := hw.west
  have hrj : (run (rotateState .south s) j).pos.1= -(run s j).pos.1 := by
    rw [rotate_run];rfl
  by_cases hr : b<(run s i).pos.1
  · by_cases hl : (run s j).pos.1<a
    · obtain ⟨xs,hx,ha,hb⟩ := anchored he (Nat.le_max_left i j) hr
      obtain ⟨ys,hy,hc,hd⟩ := anchored hw (Nat.le_max_right i j) (by omega)
      have hf := opposite_flux s (A:=s.pos.1+1) (B:= -s.pos.1+1)
        (by omega) (max i j) hx hy ha hc
      change bill ((run (rotateState .south s) j).pos.1- -a).toNat+
        (-a- -s.pos.1).toNat≤_ at hd
      rw [hrj,show -(run s j).pos.1- -a=a-(run s j).pos.1 by omega] at hd
      unfold reach at hf
      rw [rotate_run] at hf
      change 4*(_+_)≤max i j+1+2*(((run s (max i j)).pos.1+1-(s.pos.1+1)).toNat+
        (-(run s (max i j)).pos.1+1-(-s.pos.1+1)).toNat) at hf
      simp only [approach,ite_eq_right (by omega : ((run s i).pos.1-b).toNat≠0),
        ite_eq_right (by omega : (a-(run s j).pos.1).toNat≠0)]
      rw [Nat.max_def] at hf hb hd
      split at hf <;> rename_i h <;> simp only [h,ite_true,ite_false] at hb hd <;> omega
    · have h := one_clock he i
      rw [show (a-(run s j).pos.1).toNat=0 by omega]
      simp only [show bill 0=0 from rfl,show approach 0 (s.pos.1-a).toNat=0 from rfl]
      omega
  · have h := one_clock hw j
    dsimp only at h
    change 4*bill ((run (rotateState .south s) j).pos.1- -a).toNat +
      2*approach _ (-a- -s.pos.1).toNat≤_ at h
    rw [hrj,show -(run s j).pos.1- -a=a-(run s j).pos.1 by omega,
      show -a- -s.pos.1=s.pos.1-a by omega] at h
    rw [show ((run s i).pos.1-b).toNat=0 by omega]
    simp only [show bill 0=0 from rfl,show approach 0 (b-s.pos.1).toNat=0 from rfl]
    omega

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.one_clock
#print axioms LangtonsAnt.FinitePassage.Span.joint_clock
