import NotchLargeMachine

/-!
## Semantics of the symbolic corner test

The integer crop is [−4,28]² with x+y ≤ 48.  The two optional
coordinates e,f are fixed by the actual perturbation.  The search does
not know them.  An alternative branch is possible only at a site in
their cross-product with the respective three-line prefixes.
-/
namespace LangtonsAnt.LowBlack.WideNotch

def xi (p : Point) := (p.1+5).toNat
def yi (p : Point) := (p.2+5).toNat
def addr (p : Point) := xi p + 35*yi p

def Inside (p : Point) :=
  -4 ≤ p.1 ∧ p.1 ≤ 28 ∧ -4 ≤ p.2 ∧ p.2 ≤ 28 ∧ p.1+p.2 ≤ 48

instance (p : Point) : Decidable (Inside p) := by unfold Inside;infer_instance

def Slot (a e x : Nat) : Prop := x < a+3 ∨ (x < a+7 ∧ x = e)

def Possible (a b e f : Nat) (p : Point) := Slot a e (xi p) ∧ Slot b f (yi p)

private theorem allowed {a e x r : Nat} (hr : r = 0 ∨ r = e) (hp : Slot a e x) :
    permitted a r x = true := by
  simp only [permitted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  unfold Slot at hp;omega

private theorem choice {a e x r : Nat} (hr : r = 0 ∨ r = e) (hp : Slot a e x) :
    choose a r x = 0 ∨ choose a r x = e := by
  unfold choose Slot at *
  split <;> omega

private theorem addr_inj {p q : Point} (hp : Inside p) (hq : Inside q) (he : addr p = addr q) :
    p = q := by
  unfold addr xi yi at he
  unfold Inside at hp hq
  apply Prod.ext <;> omega

private theorem advance {u : State} (hi : Inside u.pos) :
    xi (step u).pos = eastWest (xi u.pos) (turn (u.board u.pos) u.dir) ∧
    yi (step u).pos = upDown (yi u.pos) (turn (u.board u.pos) u.dir) := by
  unfold Inside at hi
  simp only [step]
  cases (turn (u.board u.pos) u.dir) <;> simp [xi,yi,move,eastWest,upDown] <;> omega

private def Fits (a b e f : Nat) (u : State) (m k : Nat) :=
  ∀ p, Inside p → (k.testBit (addr p) = true ∨ ¬ Possible a b e f p) →
    u.board p = m.testBit (addr p)

private def paint (m i : Nat) (b : Bool) :=
  if b = m.testBit i then m ^^^ 2^i else m

private def note (k i : Nat) (record : Bool) := if record then k ||| 2^i else k

private theorem fits_step {a b e f : Nat} {u : State} {m k : Nat}
    (hf : Fits a b e f u m k) (hi : Inside u.pos) (record : Bool) :
    Fits a b e f (step u) (paint m (addr u.pos) (u.board u.pos))
      (note k (addr u.pos) record) := by
  intro p hp hk
  change flip u.board u.pos p = _
  by_cases he : p = u.pos
  · subst p
    rw [flip_same]
    unfold paint
    split
    · rename_i hb
      rw [Nat.testBit_xor,Nat.testBit_two_pow,hb];simp
    · rename_i hb
      cases hm : m.testBit (addr u.pos) <;> cases hq : u.board u.pos <;>
        simp [hm,hq] at hb ⊢
  · have hn : addr u.pos ≠ addr p := fun h => he (addr_inj hp hi h.symm)
    have hh : (note k (addr u.pos) record).testBit (addr p) = k.testBit (addr p) := by
      cases record <;> simp [note,Nat.testBit_or,hn]
    rw [hh] at hk
    rw [flip_other _ he,hf _ hp hk]
    unfold paint
    split
    · rw [Nat.testBit_xor,Nat.testBit_two_pow];simp [hn]
    · rfl

private theorem next {a b e f : Nat} {u : State} {m k r s t : Nat}
    (hf : Fits a b e f u m k) (hi : Inside u.pos)
    (hr : r = 0 ∨ r = e) (hs : s = 0 ∨ s = f)
    (hx : ¬ (xi u.pos < a ∨ yi u.pos < b))
    (ht : scan a b (t+1) (xi u.pos) (yi u.pos) u.dir m k r s = true) :
    ∃ m' k' r' s', Fits a b e f (step u) m' k' ∧
      (r' = 0 ∨ r' = e) ∧ (s' = 0 ∨ s' = f) ∧
      scan a b t (xi (step u).pos) (yi (step u).pos) (step u).dir m' k' r' s' = true := by
  have hg : xi u.pos ≤ 33 ∧ yi u.pos ≤ 33 ∧ xi u.pos + yi u.pos ≤ 58 := by
    unfold Inside at hi;unfold xi yi;omega
  rw [scan,ite_eq_right hx,ite_eq_left hg] at ht
  rw [(advance hi).1,(advance hi).2]
  dsimp only [step] at ht ⊢
  rw [show xi u.pos + 35*yi u.pos = addr u.pos from rfl] at ht
  by_cases hh : u.board u.pos = m.testBit (addr u.pos)
  · split at ht
    · refine ⟨_,_,r,s,fits_step hf hi false,hr,hs,?_⟩
      simpa only [paint,hh,ite_true,note,Bool.false_eq_true,ite_false] using ht
    · refine ⟨_,_,r,s,fits_step hf hi true,hr,hs,?_⟩
      simpa only [paint,hh,ite_true,note] using ((Bool.and_eq_true _ _).mp ht).1
  · have hc : Possible a b e f u.pos := by
      apply Classical.byContradiction
      intro hn
      exact hh (hf _ hi (.inr hn))
    have hk : k.testBit (addr u.pos) = false :=
      Bool.eq_false_iff.mpr (fun he => hh (hf _ hi (.inl he)))
    have he : u.board u.pos = !m.testBit (addr u.pos) := by
      cases hu : u.board u.pos <;> cases hm : m.testBit (addr u.pos) <;> simp [hu,hm] at hh ⊢
    simp only [hk,allowed hr hc.1,allowed hs hc.2,Bool.and_self,Bool.not_true,Bool.or_self,
      Bool.false_eq_true,ite_false] at ht
    refine ⟨_,_,_,_,fits_step hf hi true,choice hr hc.1,choice hs hc.2,?_⟩
    rw [paint,ite_eq_right hh,he]
    exact ((Bool.and_eq_true _ _).mp ht).2

theorem exit {a b e f t : Nat} {u : State}
    (ha : 0 < a) (hb : 0 < b)
    (h₀ : ∀ p, Inside p → ¬ Possible a b e f p → u.board p = sampleMask.testBit (addr p))
    (ht : scan a b t (xi u.pos) (yi u.pos) u.dir sampleMask 0 0 0 = true) :
    ∃ i ≤ t, xi (run u i).pos < a ∨ yi (run u i).pos < b := by
  have aux (j : Nat) (v : State) (m k r s : Nat) (hf : Fits a b e f v m k)
      (hr : r = 0 ∨ r = e) (hs : s = 0 ∨ s = f)
      (hh : scan a b j (xi v.pos) (yi v.pos) v.dir m k r s = true) :
      ∃ i ≤ j, xi (run v i).pos < a ∨ yi (run v i).pos < b := by
    induction j generalizing v m k r s with
    | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true hh⟩
    | succ j ih =>
      by_cases hx : xi v.pos < a ∨ yi v.pos < b
      · exact ⟨0,by omega,hx⟩
      have hi : Inside v.pos := by
        by_cases hg : xi v.pos ≤ 33 ∧ yi v.pos ≤ 33 ∧ xi v.pos + yi v.pos ≤ 58
        · unfold xi yi at hg hx;unfold Inside;omega
        · simp [scan,hx,hg] at hh
      obtain ⟨m',k',r',s',hv,hr',hs',hh'⟩ := next hf hi hr hs hx hh
      obtain ⟨i,he,hj⟩ := ih _ _ _ _ _ hv hr' hs' hh'
      refine ⟨1+i,by omega,?_⟩
      rw [run_add]
      exact hj
  apply aux t u sampleMask 0 0 0 _ (.inl rfl) (.inl rfl) ht
  intro p hp h
  apply h₀ p hp
  rcases h with h | h
  · have hx : (0 : Nat).testBit (addr p) = false :=
      Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))
    rw [hx] at h;contradiction
  · exact h

end LangtonsAnt.LowBlack.WideNotch
