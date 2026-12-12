import TenWay

namespace LangtonsAnt.WidthTen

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
    (H : Int)-1 = 2 ∧ horizontalDir east = .east ∧ b >>> (11*((X:Int)-1).toNat) = seedBits := by
  have h : ((X:Int)-1).toNat = X-1 := by omega
  simp only [seedNat,Bool.and_eq_true,beq_iff_eq,h, and_assoc]
  cases east <;> simp [horizontalDir] <;> omega

/-- Nat-only paired replay. X and H are one-based, so zero encodes the
first position west of the cut or below the strip. The budget k means
2k+1 one-step observations in the original executable. -/
def goNat : Nat → Nat → Nat → Nat → Bool → Outcome
  | k, b, X, H, east =>
    if wallNat H then .wall
    else if X == 0 then .west b ((H:Int)-1)
    else if seedNat b X H east then .seed
    else match k with
    | 0 => .timeout
    | k+1 =>
      let a := 11*(X-1)
      let i := a+H-1
      let up := b.testBit i == east
      let M := dNat H up
      if wallNat M then .wall
      else
        let j := a+M-1
        let right := b.testBit j != up
        goNat k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (dNat X right) (dNat M right) right

/-- Exact refinement of the previously verified reference first-stop replay.
The first turn is vertical; at the middle substep the two read cells are
distinct, hence its colour can be read from the original mask. -/
theorem goNat_eq_go (k b X H : Nat) (east : Bool) :
    goNat k b X H east =
      go (2*k+1) b ((X:Int)-1) ((H:Int)-1) (horizontalDir east) := by
  induction k generalizing b X H east with
  | zero =>
    unfold goNat
    change _ = go 1 _ _ _ _
    by_cases hw : wallNat H = true
    · rw [ite_eq_left hw,go,ite_eq_left ((wallNat_iff H).mp hw)]
    have hw' := mt (wallNat_iff H).mpr hw
    rw [ite_eq_right hw,go,ite_eq_right hw']
    by_cases hx : X=0
    · rw [ite_eq_left (by simp [hx] : (X == 0) = true),
        ite_eq_left (by omega : (X:Int)-1 < 0)]
    · rw [ite_eq_right (by simp [hx] : ¬ (X == 0) = true),
        ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
      by_cases hs : seedNat b X H east = true
      · rw [ite_eq_left hs,ite_eq_left ((seedNat_iff ..).mp hs)]
      · rw [ite_eq_right hs,ite_eq_right (mt (seedNat_iff ..).mpr hs)]
        rfl
  | succ k ih =>
    unfold goNat
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,go]
    by_cases hw : wallNat H = true
    · rw [ite_eq_left hw,ite_eq_left ((wallNat_iff H).mp hw)]
    have hw' := mt (wallNat_iff H).mpr hw
    rw [ite_eq_right hw,ite_eq_right hw']
    by_cases hx : X=0
    · rw [ite_eq_left (by simp [hx] : (X == 0) = true),
        ite_eq_left (by omega : (X:Int)-1 < 0)]
    rw [ite_eq_right (by simp [hx] : ¬ (X == 0) = true),
        ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    by_cases hs : seedNat b X H east = true
    · rw [ite_eq_left hs,ite_eq_left ((seedNat_iff ..).mp hs)]
    rw [ite_eq_right hs,ite_eq_right (mt (seedNat_iff ..).mpr hs)]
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
    change (if wallNat M then .wall else _) =
      go (2*k+1+1) (b ^^^ 2^i) ((X:Int)-1+dx (verticalDir up))
        ((H:Int)-1+dy (verticalDir up)) (verticalDir up)
    rw [verticalDir_dx,Int.add_zero,← hm,go]
    by_cases hwm : wallNat M = true
    · rw [ite_eq_left hwm,ite_eq_left ((wallNat_iff M).mp hwm)]
    have hwm' := mt (wallNat_iff M).mpr hwm
    rw [ite_eq_right hwm,ite_eq_right hwm',
      ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    have hv : ¬ ((M:Int)-1 = 2 ∧ verticalDir up = .east ∧
        (b ^^^ 2^i) >>> (11*((X:Int)-1).toNat) = seedBits) := by
      intro h
      have ne (u : Bool) : verticalDir u ≠ .east := by cases u <;> decide
      exact ne up h.2.1
    rw [ite_eq_right hv]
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
    exact ih _ _ _ _

theorem goNat_atLaunch (k b y : Nat) :
    goNat k b 1 (y+1) true = go (2*k+1) b 0 (y:Int) .east := by
  have h := goNat_eq_go k b 1 (y+1) true
  simpa [horizontalDir,Int.natCast_succ] using h

#print axioms goNat_eq_go
#print axioms goNat_atLaunch

end LangtonsAnt.WidthTen
