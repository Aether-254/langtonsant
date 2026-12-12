import LocalDelay

/-!
# Paired natural-number refinement of the record-aware verifier

The horizontal phases admit two at a time, using one-based coordinate,
height and running record. This adapts TenFastPair to the bounded replay
with record and progress checks. The refinement below is an equality of
verified Booleans for every input, not just those in a generated frontier.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Paired
open WidthTen (seedBits)

private def horizontalDir (east : Bool) : Direction := if east then .east else .west
private def verticalDir (up : Bool) : Direction := if up then .north else .south

private theorem verticalDir_dy (u : Bool) : dy (verticalDir u) = if u then 1 else -1 := by
  cases u <;> rfl
private theorem verticalDir_dx (u : Bool) : dx (verticalDir u) = 0 := by cases u <;> rfl
private theorem horizontalDir_dy (e : Bool) : dy (horizontalDir e) = if e then 1 else -1 := by
  cases e <;> rfl
private theorem horizontalDir_dx (e : Bool) : dx (horizontalDir e) = if e then 1 else -1 := by
  cases e <;> rfl
private theorem turn_horizontal (c e : Bool) :
    turn c (horizontalDir e) = verticalDir (c == e) := by cases c <;> cases e <;> rfl
private theorem turn_vertical (c u : Bool) :
    turn c (verticalDir u) = horizontalDir (c != u) := by cases c <;> cases u <;> rfl

private def dNat (n : Nat) (up : Bool) := if up then n+1 else n-1

private theorem dNat_eq {n : Nat} (hn : 0 < n) (u : Bool) :
    (dNat n u : Int) = (n:Int) + (if u then 1 else -1) := by
  cases u <;> simp [dNat] <;> omega

private theorem dNat_ne (n : Nat) (hn : 0 < n) (u : Bool) : dNat n u ≠ n := by
  have h := dNat_eq hn u
  cases u <;> simp at h <;> omega

private def wallNat (H : Nat) := H == 0 || 12 ≤ H

private theorem wallNat_iff (H : Nat) :
    wallNat H = true ↔ (H : Int)-1 < 0 ∨ 10 < (H : Int)-1 := by
  simp only [wallNat,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

private def seedNat (b X H : Nat) (east : Bool) :=
  H == 3 && east && (b >>> (11*(X-1))) == seedBits

private theorem seedNat_iff (b X H : Nat) (east : Bool) :
    seedNat b X H east = true ↔
    true = true ∧ (H : Int)-1 = 2 ∧ horizontalDir east = .east ∧ b >>> (11*((X:Int)-1).toNat) = seedBits := by
  have h : ((X:Int)-1).toNat = X-1 := by omega
  simp only [seedNat,Bool.and_eq_true,beq_iff_eq,h, and_assoc]
  cases east <;> simp [horizontalDir] <;> omega

private theorem left_iff (accept : Nat → Bool) (b m : Nat) :
    (decide (m < 32) && accept (32*b+m)) =
      (decide ((-1:Int) ≤ (m:Int)-1 ∧ (m:Int)-1 < 31) && accept (encode b ((m:Int)-1))) := by
  have hm : encode b ((m:Int)-1) = 32*b+m := by unfold encode; omega
  simp only [hm,show ((-1:Int) ≤ (m:Int)-1 ∧ (m:Int)-1 < 31) = (m < 32) by
    apply propext; omega]

private theorem record_iff (m X H : Nat) :
    (m < X ∧ H ≤ 6) ↔ ((m:Int)-1 < (X:Int)-1 ∧ (H:Int)-1 < 6) := by omega

def paired (limit : Nat) (accept : Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | k,b,m,X,H,east =>
    if wallNat H then true
    else if X == 0 then decide (m < 32) && accept (32*b+m)
    else if m < X ∧ H ≤ 6 then true
    else if seedNat b X H east then true
    else if limit < X then false
    else match k with
    | 0 => false
    | k+1 =>
      let a := 11*(X-1)
      let i := a+H-1
      let up := b.testBit i == east
      let M := dNat H up
      if wallNat M then true
      else
        let j := a+M-1
        let right := b.testBit j != up
        paired limit accept k (b ^^^ (1 <<< i) ^^^ (1 <<< j))
          (max m X) (dNat X right) (dNat M right) right

theorem paired_eq (limit : Nat) (accept : Nat → Bool) (k b m X H : Nat) (east : Bool) :
    paired limit accept k b m X H east =
      verify true limit accept (2*k+1) b ((m:Int)-1) ((X:Int)-1) ((H:Int)-1)
        (horizontalDir east) := by
  induction k generalizing b m X H east with
  | zero =>
    unfold paired
    change _ = verify true limit accept 1 _ _ _ _ _
    rw [verify]
    by_cases hw : wallNat H = true
    · rw [ite_eq_left hw,ite_eq_left ((wallNat_iff H).mp hw)]
    have hw' := mt (wallNat_iff H).mpr hw
    rw [ite_eq_right hw,ite_eq_right hw']
    by_cases hx : X=0
    · rw [ite_eq_left (by simp [hx] : (X == 0) = true),
        ite_eq_left (by omega : (X:Int)-1 < 0)]
      exact left_iff _ _ _
    rw [ite_eq_right (by simp [hx] : ¬ (X == 0) = true),
        ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    by_cases hr : m < X ∧ H ≤ 6
    · rw [ite_eq_left hr,ite_eq_left ((record_iff ..).mp hr)]
    rw [ite_eq_right hr,ite_eq_right (mt (record_iff ..).mpr hr)]
    by_cases hs : seedNat b X H east = true
    · rw [ite_eq_left hs,ite_eq_left ((seedNat_iff ..).mp hs)]
    rw [ite_eq_right hs,ite_eq_right (mt (seedNat_iff ..).mpr hs)]
    by_cases hcap : limit < X
    · rw [ite_eq_left hcap,ite_eq_left (by omega : (limit:Int) ≤ (X:Int)-1)]
    rw [ite_eq_right hcap,ite_eq_right (by omega : ¬ (limit:Int) ≤ (X:Int)-1)]
    rfl
  | succ k ih =>
    unfold paired
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,verify]
    by_cases hw : wallNat H = true
    · rw [ite_eq_left hw,ite_eq_left ((wallNat_iff H).mp hw)]
    have hw' := mt (wallNat_iff H).mpr hw
    rw [ite_eq_right hw,ite_eq_right hw']
    by_cases hx : X=0
    · rw [ite_eq_left (by simp [hx] : (X == 0) = true),
        ite_eq_left (by omega : (X:Int)-1 < 0)]
      exact left_iff _ _ _
    rw [ite_eq_right (by simp [hx] : ¬ (X == 0) = true),
        ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    by_cases hr : m < X ∧ H ≤ 6
    · rw [ite_eq_left hr,ite_eq_left ((record_iff ..).mp hr)]
    rw [ite_eq_right hr,ite_eq_right (mt (record_iff ..).mpr hr)]
    by_cases hs : seedNat b X H east = true
    · rw [ite_eq_left hs,ite_eq_left ((seedNat_iff ..).mp hs)]
    rw [ite_eq_right hs,ite_eq_right (mt (seedNat_iff ..).mpr hs)]
    by_cases hcap : limit < X
    · rw [ite_eq_left hcap,ite_eq_left (by omega : (limit:Int) ≤ (X:Int)-1)]
    rw [ite_eq_right hcap,ite_eq_right (by omega : ¬ (limit:Int) ≤ (X:Int)-1)]
    have hp : 0 < H := by omega
    have hX : 0 < X := by omega
    have hi : 11*((X:Int)-1).toNat+((H:Int)-1).toNat = 11*(X-1)+H-1 := by omega
    rw [hi]
    dsimp only
    rw [turn_horizontal]
    let i := 11*(X-1)+H-1
    let up := b.testBit i == east
    let M := dNat H up
    have hm : (M:Int)-1 = (H:Int)-1+dy (verticalDir up) := by
      have he := dNat_eq hp up
      rw [verticalDir_dy]
      change (M : Int) = _ at he
      omega
    change (if wallNat M then true else _) =
      verify true limit accept (2*k+1+1) (b ^^^ 2^i) (max ((m:Int)-1) ((X:Int)-1)) ((X:Int)-1+dx (verticalDir up))
        ((H:Int)-1+dy (verticalDir up)) (verticalDir up)
    rw [verticalDir_dx,Int.add_zero,← hm,verify]
    by_cases hwm : wallNat M = true
    · rw [ite_eq_left hwm,ite_eq_left ((wallNat_iff M).mp hwm)]
    have hwm' := mt (wallNat_iff M).mpr hwm
    rw [ite_eq_right hwm,ite_eq_right hwm',
      ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    have hrm : ¬ (max ((m:Int)-1) ((X:Int)-1) < (X:Int)-1 ∧ (M:Int)-1 < 6) := by omega
    rw [ite_eq_right hrm]
    have hv : ¬ (true = true ∧ (M:Int)-1 = 2 ∧ verticalDir up = .east ∧
        (b ^^^ 2^i) >>> (11*((X:Int)-1).toNat) = seedBits) := by
      intro h
      have ne (u : Bool) : verticalDir u ≠ .east := by cases u <;> decide
      exact ne up h.2.2.1
    rw [ite_eq_right hv,ite_eq_right (by omega : ¬ (limit:Int) ≤ (X:Int)-1)]
    have hm' : max (max ((m:Int)-1) ((X:Int)-1)) ((X:Int)-1) = ((max m X:Nat):Int)-1 := by
      omega
    rw [hm']
    have hmp : 0 < M := by omega
    let j := 11*(X-1)+M-1
    have hj : 11*((X:Int)-1).toNat+((M:Int)-1).toNat = j := by dsimp [j]; omega
    have hij : i ≠ j := by
      have hne := dNat_ne H hp up
      change M ≠ H at hne
      dsimp [i,j]
      omega
    have heq : (b ^^^ 2^i).testBit j = b.testBit j := by
      rw [Nat.testBit_xor,Nat.testBit_two_pow]
      simp [hij]
    rw [hj]
    dsimp only
    rw [heq,turn_vertical]
    let r := b.testBit j != up
    have hx' : (dNat X r : Int)-1 = (X:Int)-1+dx (horizontalDir r) := by
      have hh := dNat_eq hX r
      rw [horizontalDir_dx]
      omega
    have hm' : (dNat M r : Int)-1 = (M:Int)-1+dy (horizontalDir r) := by
      have hh := dNat_eq hmp r
      rw [horizontalDir_dy]
      omega
    rw [← hx',← hm']
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
    exact ih _ _ _ _ _

def guardNat (limit k : Nat) (accept : Nat → Bool) (v : Nat) : Bool :=
  [3,5,7,9,11].all fun H => paired limit accept k (v/32) (v%32) 1 H true

theorem guardNat_eq (limit k : Nat) (accept : Nat → Bool) :
    guardNat limit k accept = guard true (limit:Int) (2*k+1) accept := by
  funext v
  have hmod : ((v%32:Nat):Int) = (v:Int)%32 := by omega
  simp only [guardNat,guard,WidthTen.launches,List.all_cons,List.all_nil,paired_eq,hmod]
  rfl

theorem nextNat {s : State} {X B : Int} {N n limit k : Nat} {accept : Nat → Bool}
    {T : MaskTree} (a : Local.Window s X B N) (hg : Local.noSeed X true B s N)
    (hend : X+limit ≤ (run s N).pos.1)
    (hprev : Waiting s X B N n (holds T))
    (hok : T.all (guardNat limit k accept) = true) :
    Waiting s X B N (n+1) accept := by
  rw [guardNat_eq] at hok
  exact Local.next a hg (by omega) hend hprev hok

#print axioms paired_eq
#print axioms guardNat_eq
#print axioms nextNat

end LangtonsAnt.WhiteBarrier.RecordDelay.Paired
