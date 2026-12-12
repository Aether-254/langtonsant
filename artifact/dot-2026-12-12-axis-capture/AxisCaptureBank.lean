import AxisCaptureMachine
import SevenBridge

/-! A lossless widening of the eight-column replay bank. Only cells
on and east of the original cut are constrained. -/
namespace LangtonsAnt.FreshPieces.Seven.Rendezvous

theorem spread_bit {n a : Nat} (ha : a < 2^(8*n)) (i j : Nat) (hj : j<32) :
    (spread n a).testBit (32*i+j) = (decide (j<8) && a.testBit (8*i+j)) := by
  induction n generalizing a i with
  | zero =>
    have hz : a=0 := by simp at ha; omega
    simp [hz,spread]
  | succ n ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,decide_eq_false (by omega : ¬j≥32),
        Bool.false_and,Bool.or_false]
    | succ i =>
      have ht : a >>> 8 < 2^(8*n) := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),←Nat.pow_add,
          ←Nat.mul_succ]
        exact ha
      rw [decide_eq_false (by omega : ¬32*(i+1)+j<8),
          decide_eq_true (by omega : 32*(i+1)+j≥32),Bool.false_and,Bool.true_and,
          Bool.false_or,show 32*(i+1)+j-32=32*i+j by omega,ih ht,Nat.testBit_shiftRight,
          show 8+(8*i+j)=8*(i+1)+j by omega]

def Bank (s : State) (X Y : Int) (b : Nat) : Prop :=
  ∀ r : Point, X≤r.1 → s.board r = tint b (rel X Y r)

variable {s : State} {X Y : Int} {a b : Nat}

set_option exponentiation.threshold 512 in
theorem widen (h : Lone s X Y a) (ha : a<2^512) : Bank s X Y (spread 64 a) := by
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [h r hr,tint]
  split
  · rename_i hf
    have hf' : (rel X Y r).1.toNat<32 := by omega
    rw [index,spread_bit (n:=64) ha _ _ hf',Bool.and_eq_true,decide_eq_true_eq]
    unfold live
    unfold Frame cell
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by omega,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by omega,h₂⟩
  · rename_i hf
    simp only [live,Frame,Bool.false_eq_true,iff_false]
    intro he
    omega

theorem index_inj {p q : Point} (hp : frame p) (hq : frame q) :
    index p=index q ↔ p=q := by
  unfold frame at *
  unfold index
  rw [Prod.ext_iff]
  omega

theorem Bank.current (h : Bank s X Y b) (hf : frame (rel X Y s.pos)) :
    s.board s.pos = b.testBit (index (rel X Y s.pos)) := by
  have hx : X≤s.pos.1 := by simp only [frame,rel] at hf; omega
  unfold frame at hf
  rw [h _ hx,tint,ite_eq_left hf]

theorem Bank.step (h : Bank s X Y b) (hf : frame (rel X Y s.pos)) :
    Bank (LangtonsAnt.step s) X Y (b ^^^ 2^index (rel X Y s.pos)) := by
  intro r hr
  change flip s.board s.pos r = _
  by_cases he : r=s.pos
  · subst r
    unfold frame at hf
    rw [flip_same,h.current hf,tint,ite_eq_left hf]
    simp [Nat.testBit_xor]
  · rw [flip_other _ he,h _ hr]
    by_cases hf' : frame (rel X Y r)
    · have hne : index (rel X Y s.pos) ≠ index (rel X Y r) := by
        intro hpr
        exact he ((rel_inj X Y _ _).mp ((index_inj hf hf').mp hpr)).symm
      simp [tint,show 0≤(rel X Y r).1 ∧ (rel X Y r).1<32 ∧ -32≤(rel X Y r).2 from hf',
        Nat.testBit_xor,hne]
    · unfold frame at hf'
      simp [tint,hf']

#print axioms widen
#print axioms Bank.step

end LangtonsAnt.FreshPieces.Seven.Rendezvous
