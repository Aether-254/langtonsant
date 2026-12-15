import HaloCredits

/-!
# The packed step and the physical turn

One-based slots have the west exit in column zero. A lane index of
zero is west, one is east. The ordinary one-step checker instead uses
the four clockwise direction numbers, beginning at north.
-/

namespace LangtonsAnt.FreshPieces.Halo
open Tenth (Inside Allowed travel nibble bump)

theorem index_slot {p : Point} (hp : Allowed p) : indexPoint (Eight.slot p)=p :=
  Dawn.index_slot hp

theorem slot_cell {p : Point} (hp : Inside p) : Eight.slot p-1=Eight.cell p := by
  unfold Inside at hp
  unfold Eight.slot Eight.cell
  omega

theorem read_bit (b j : Nat) : 1 &&& (b >>> j) = if b.testBit j then 1 else 0 := by
  have hm : 1 &&& (b >>> j) ≤ 1 := Nat.and_le_left
  simp only [Nat.testBit,bne_iff_ne]
  split <;> omega

theorem decDir_dir (d : Direction) : decDir (dir d) = d := by cases d <;> rfl

theorem orient_eq (b j : Nat) (d : Direction) :
    orient b j (dir d) = dir (turn (b.testBit (j-1)) d) := by
  change (dir d+1+2*(1 &&& (b >>> (j-1))))%4=_
  rw [read_bit]
  cases b.testBit (j-1) <;> cases d <;> decide

theorem hop_eq (j : Nat) (d : Direction) : hop j (dir d) = Eight.jump j d := by
  cases d
  · change j+32-16=j+16; omega
  · change j+17-16=j+1; omega
  · change j+0-16=j-16; omega
  · change j+15-16=j-1; omega

private def creditAt (x : Nat) : Nat :=
  Nat.land 4294967295 (Nat.shiftRight 1298074253321695479970900652064768 (Nat.mul 32 x))

private def creditTest : Bool :=
  (List.range 14).all fun x =>
    creditAt x == if x=1 then 270532609 else if x=2 then 2097280 else if x=3 then 16384 else 0

private theorem credit_ok : creditTest = true := by decide +kernel

theorem chargeOn_eq (j z : Nat) (d : Direction) (hx : j%16≤13) :
    chargeOn z j (dir d) = renew z j d := by
  cases d
  · rfl
  · have hr := List.all_eq_true.mp credit_ok (j%16) (List.mem_range.mpr (by omega))
    change z + creditAt (j%16) = _
    rw [beq_iff_eq.mp hr,renew]
    by_cases ha : j%16=1
    · simp [ha]
    by_cases hb : j%16=2
    · simp [hb]
    by_cases hc : j%16=3 <;> simp [ha,hb,hc]
  · rfl
  · rfl

theorem lane_charge (j z e : Nat) (hx : j%16≤13) (he : e≤1) :
    Nat.add z (Nat.mul e (Nat.land 4294967295
      (Nat.shiftRight 1298074253321695479970900652064768 (Nat.mul 32 (Nat.mod j 16))))) =
    renew z j (ew e) := by
  rw [← chargeOn_eq _ _ _ hx]
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · change z+0*creditAt (j%16)=z
    omega
  · change z+1*creditAt (j%16)=z+creditAt (j%16)
    omega

theorem renew_pack {p : Point} (hp : Inside p) (c q v w : Nat) (d : Direction) :
    renew (pack c q v w) (Eight.slot p) d =
      pack c (bump 1 q p (move p d)) (bump 2 v p (move p d)) (bump 3 w p (move p d)) := by
  have h : Allowed p := by unfold Inside at hp;unfold Allowed;omega
  have hn := nibble h
  unfold Inside at hp
  by_cases hd : d=.east
  · subst d
    have he (i : Nat) (v : Nat) : bump (i:Int) v p (move p .east) =
        if (p.1+1).toNat = i then v+1 else v := by
      simp only [bump,move,show p.1<(i:Int) ∧ (i:Int)≤p.1+1 ↔ (p.1+1).toNat=i by omega]
    erw [renew,hn,he 1,he 2,he 3]
    rcases (show (p.1+1).toNat=1 ∨ (p.1+1).toNat=2 ∨ (p.1+1).toNat=3 ∨ 3<(p.1+1).toNat by omega) with h|h|h|h
    · simp [h,pack,code]; omega
    · simp [h,pack,code]; omega
    · simp [h,pack,code]; omega
    · have h₁ : (p.1+1).toNat≠1 := by omega
      have h₂ : (p.1+1).toNat≠2 := by omega
      have h₃ : (p.1+1).toNat≠3 := by omega
      simp [h₁,h₂,h₃]
  · have he (i : Int) (v : Nat) : bump i v p (move p d)=v := by
      have hm : (move p d).1≤p.1 := by cases d <;> simp_all [move] <;> omega
      rw [bump,ite_eq_right (by omega)]
    rw [he,he,he]
    cases d <;> simp_all [renew]

def Clock (f : Nat) : Direction → Prop
  | .east | .west => f%2=0
  | .north | .south => f%2=1

theorem Clock.step {f : Nat} {d : Direction} (h : Clock (f+1) d) (b : Bool) :
    Clock f (turn b d) := by
  cases d <;> cases b <;> simp [Clock,turn,Direction.left,Direction.right] at * <;> omega

theorem after_step {p : Point} (hp : Inside p) (d : Direction) (f u k b a q v w : Nat) :
    let e := turn (b.testBit (Eight.cell p)) d
    after f u (Eight.slot p) (dir d) k b a (pack k q v w) =
      walk f k (b ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) a
        (pack k (bump 1 q p (move p e)) (bump 2 v p (move p e)) (bump 3 w p (move p e)))
        (Eight.slot (move p e)) (dir e) := by
  have h : Allowed p := by unfold Allowed;unfold Inside at hp;omega
  have hx : Eight.slot p%16 ≤ 13 := by rw [nibble h]; unfold Inside at hp;omega
  have hbit : Nat.shiftLeft 1 (Nat.sub (Eight.slot p) 1) = 2^Eight.cell p := by
    change 1 <<< (Eight.slot p - 1) = _
    rw [slot_cell hp]
    exact Nat.one_shiftLeft _
  dsimp only [after]
  rw [orient_eq,hbit,chargeOn_eq _ _ _ hx,hop_eq,renew_pack hp,(travel hp _).2.1,slot_cell hp]
  rfl

#print axioms after_step
#print axioms lane_charge

end LangtonsAnt.FreshPieces.Halo
