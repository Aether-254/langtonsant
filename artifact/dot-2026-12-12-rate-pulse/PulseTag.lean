import PulseMachine

/-!
# Correctness of two-bit addressing for the corner checker

Only the low coordinate needs a bound: addresses are injective for
0 ≤ x < 64 and arbitrary natural y. Newly consulted sites take the
physical color, and afterwards a tag always fixes that site's color.
-/
namespace LangtonsAnt.FinitePassage.Pulse

theorem tag_lt (w j : Nat) : tag w j < 4 :=
  Nat.lt_of_le_of_lt (Nat.and_le_left (n:=3)) (by decide)

private theorem tag_bit (w j k : Nat) :
    (tag w j).testBit k=(decide (k<2) && w.testBit (2*j+k)) := by
  change ((3:Nat) &&& (w >>> (2*j))).testBit k=_
  rw [Nat.and_comm,show (3:Nat)=2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem small_bit {v k : Nat} (hv : v<4) (hk : 2≤k) : v.testBit k=false := by
  have h := Nat.testBit_mod_two_pow v 2 k
  rw [Nat.mod_eq_of_lt hv,decide_eq_false (by omega : ¬k<2)] at h
  exact h

theorem tag_paint (w i j : Nat) {v : Nat} (hv : v<4) :
    tag (paint w j v) i = if i=j then v else tag w i := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (tag (w ^^^ ((tag w j ^^^ v) <<< (2*j))) i).testBit k=_
  rw [tag_bit,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_xor]
  by_cases hk : k<2
  · rw [decide_eq_true hk,Bool.true_and]
    by_cases hi : i=j
    · subst i
      rw [ite_eq_left rfl,decide_eq_true (by omega : 2*j+k≥2*j),
        Bool.true_and,Nat.add_sub_cancel_left,tag_bit,decide_eq_true hk,Bool.true_and,
        ←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    rw [ite_eq_right hi,tag_bit w i k,decide_eq_true hk,Bool.true_and]
    by_cases he : 2*i+k≥2*j
    · have hp : 2≤2*i+k-2*j := by omega
      rw [small_bit (tag_lt w j) hp,small_bit hv hp]
      simp
    rw [decide_eq_false he]
    simp
  rw [decide_eq_false hk,Bool.false_and]
  split
  · exact (small_bit hv (by omega)).symm
  exact (small_bit (tag_lt w i) (by omega)).symm

def slot (x y : Nat) := 64*y+x
def point (X Y : Int) (x y : Nat) : Point := (X+3-x,Y-4+y)

theorem slot_inj {x y x' y' : Nat} (hx : x<64) (hx' : x'<64)
    (h : slot x y=slot x' y') : x=x' ∧ y=y' := by unfold slot at h;omega

theorem interior_iff {x : Nat} (hx : x<64) (y : Nat) :
    interior (slot x y)=true ↔ 4≤x ∧ 4≤y := by
  simp only [interior,slot,Bool.and_eq_true,Nat.ble_eq]
  change 256≤64*y+x ∧ 4≤(64*y+x)%64 ↔ _
  omega

def Admits (w j : Nat) (c : Bool) : Prop :=
  (tag w j=0 ∧ (c=true → interior j=true)) ∨ tag w j=(if c then 1 else 2)

def Fits (X Y : Int) (b : Board) (w : Nat) : Prop :=
  ∀ x y : Nat, x<64 → Admits w (slot x y) (b (point X Y x y))

theorem Fits.blank {X Y : Int} {b : Board}
    (h : ∀ p : Point, X≤p.1 ∨ p.2<Y → b p=false) : Fits X Y b 0 := by
  intro x y hx
  refine .inl ⟨?_,?_⟩
  · change (3 &&& (0 >>> (2*slot x y)))=0
    simp
  intro hb
  rw [interior_iff hx y]
  apply Classical.byContradiction
  intro he
  have hi : X≤(point X Y x y).1 ∨ (point X Y x y).2<Y := by unfold point;omega
  rw [h _ hi] at hb
  contradiction

theorem Fits.flip {X Y : Int} {b : Board} {w x y : Nat} (h : Fits X Y b w) (hx : x<64) :
    Fits X Y (LangtonsAnt.flip b (point X Y x y))
      (paint w (slot x y) (if b (point X Y x y) then 2 else 1)) := by
  intro i k hi
  unfold Admits
  rw [tag_paint _ _ _ (by split <;> decide)]
  by_cases he : slot i k=slot x y
  · obtain ⟨rfl,rfl⟩ := slot_inj hi hx he
    right
    rw [ite_eq_left rfl,LangtonsAnt.flip,ite_eq_left rfl]
    cases b (point X Y i k) <;> rfl
  have hp : point X Y i k≠point X Y x y := by
    unfold point slot at *
    intro hm
    have := Prod.mk.inj hm
    omega
  rw [ite_eq_right he,LangtonsAnt.flip,ite_eq_right hp]
  exact h i k hi

theorem Admits.white {w j : Nat} (h : Admits w j false) : tag w j≠1 := by
  simp only [Admits,Bool.false_eq_true,ite_false] at h
  omega

theorem Admits.black {w j : Nat} (h : Admits w j true) : blocked w j=false := by
  unfold blocked
  rcases h with h|h
  · rw [h.1,h.2 rfl];rfl
  change tag w j=1 at h
  rw [h];rfl

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.tag_paint
#print axioms LangtonsAnt.FinitePassage.Pulse.Fits.blank
#print axioms LangtonsAnt.FinitePassage.Pulse.Fits.flip
