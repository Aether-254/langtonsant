import FootprintWindow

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


/-- Nat-paired evaluation of the cap test. Once the limit is exceeded,
reuse the already-verified paired outcome checker and demand a seed. -/
def goNatCap (cap : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | k, b, X, H, east =>
    if cap < X then decide (goNat k b X H east = .seed)
    else if wallNat H then true
    else if X == 0 then true
    else if seedNat b X H east then true
    else match k with
    | 0 => true
    | k+1 =>
      let a := 11*(X-1)
      let i := a+H-1
      let up := b.testBit i == east
      let M := dNat H up
      if wallNat M then true
      else
        let j := a+M-1
        let right := b.testBit j != up
        goNatCap cap k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (dNat X right) (dNat M right) right

theorem goNatCap_eq_capCheck (cap k b X H : Nat) (east : Bool) :
    goNatCap cap k b X H east =
      capCheck ((cap:Int)-1) (2*k+1) b ((X:Int)-1) ((H:Int)-1) (horizontalDir east) := by
  induction k generalizing b X H east with
  | zero =>
    unfold goNatCap
    change _ = capCheck _ 1 _ _ _ _
    rw [capCheck]
    by_cases hc : cap < X
    · rw [ite_eq_left hc,ite_eq_left (by omega : (cap:Int)-1 < (X:Int)-1),goNat_eq_go]
      cases east <;> rfl
    rw [ite_eq_right hc,ite_eq_right (by omega : ¬ (cap:Int)-1 < (X:Int)-1)]
    by_cases hw : wallNat H = true
    · rw [ite_eq_left hw,ite_eq_left ((wallNat_iff H).mp hw)]
    rw [ite_eq_right hw,ite_eq_right (mt (wallNat_iff H).mpr hw)]
    by_cases hx : X=0
    · rw [ite_eq_left (by simp [hx] : (X == 0) = true),
        ite_eq_left (by omega : (X:Int)-1 < 0)]
    rw [ite_eq_right (by simp [hx] : ¬ (X == 0) = true),
        ite_eq_right (by omega : ¬ (X:Int)-1 < 0)]
    by_cases hs : seedNat b X H east = true
    · rw [ite_eq_left hs,ite_eq_left ((seedNat_iff ..).mp hs)]
    rw [ite_eq_right hs,ite_eq_right (mt (seedNat_iff ..).mpr hs)]
    dsimp only
    rw [turn_horizontal,verticalDir_dx,Int.add_zero,capCheck]
    simp only [ite_eq_right (by omega : ¬ (cap:Int)-1 < (X:Int)-1)]
  | succ k ih =>
    unfold goNatCap
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,capCheck]
    by_cases hc : cap < X
    · rw [ite_eq_left hc,ite_eq_left (by omega : (cap:Int)-1 < (X:Int)-1),goNat_eq_go]
      rw [show 2*(k+1)+1=(2*k+2).succ by omega]
      cases east <;> rfl
    rw [ite_eq_right hc,ite_eq_right (by omega : ¬ (cap:Int)-1 < (X:Int)-1)]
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
    change (if wallNat M then true else _) =
      capCheck ((cap:Int)-1) (2*k+1+1) (b ^^^ 2^i) ((X:Int)-1+dx (verticalDir up))
        ((H:Int)-1+dy (verticalDir up)) (verticalDir up)
    rw [verticalDir_dx,Int.add_zero,← hm,capCheck,
      ite_eq_right (by omega : ¬ (cap:Int)-1 < (X:Int)-1)]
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
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
    exact ih _ _ _ _

theorem goNatCap_atLaunch (cap k b y : Nat) :
    goNatCap cap k b 1 (y+1) true = capCheck ((cap:Int)-1) (2*k+1) b 0 (y:Int) .east := by
  have h := goNatCap_eq_capCheck cap k b 1 (y+1) true
  simpa [horizontalDir,Int.natCast_succ] using h

def fastFootprintRow (k cap : Nat) (r : Row) : Bool :=
  launches.all fun y =>
    if r.l.east y = 0 then true else goNatCap cap k r.z 1 (y.toNat+1) true

theorem fastFootprintRow_eq (k cap : Nat) (r : Row) :
    fastFootprintRow k cap r = checkFootprintRow k ((cap:Int)-1) r := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastFootprintRow,checkFootprintRow,List.all_eq_true]
  have hh (y : Int) (hy : y ∈ launches) :
      goNatCap cap k r.z 1 (y.toNat+1) true = capCheck ((cap:Int)-1) (2*k+1) r.z 0 y .east := by
    have hpos : 0 ≤ y := by
      simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
      omega
    rw [goNatCap_atLaunch,Int.toNat_of_nonneg hpos]
  constructor <;> intro h y hy
  · simpa only [hh y hy] using h y hy
  · simpa only [hh y hy] using h y hy

def fastFootprintChunk (w n k cap : Nat) (rows : Nat → Row) (j : Nat) : Bool :=
  (List.range w).all fun i => if j*w+i < n then fastFootprintRow k cap (rows (j*w+i)) else true

theorem fastFootprintChunk_eq (w n k cap : Nat) (rows : Nat → Row) (j : Nat) :
    fastFootprintChunk w n k cap rows j = checkFootprintChunk w n k ((cap:Int)-1) rows j := by
  simp only [fastFootprintChunk,checkFootprintChunk,fastFootprintRow_eq]

theorem fastFootprintChunk_join {w n k cap : Nat} {rows : Nat → Row} {j : Nat}
    (hl : fastFootprintChunk w n k cap rows (2*j) = true)
    (hr : fastFootprintChunk w n k cap rows (2*j+1) = true) :
    fastFootprintChunk (w+w) n k cap rows j = true := by
  simp only [fastFootprintChunk_eq] at *
  exact checkFootprintChunk_join hl hr

theorem footprintRight_of_fast_chunks {w n k cap : Nat} {rows : Nat → Row}
    (hw : 0 < w)
    (hc : ∀ j < (n+w-1)/w, fastFootprintChunk w n k cap rows j = true) :
    FootprintRight (RowAt rows n) k ((cap:Int)-1) :=
  footprintRight_of_chunks hw (by simpa only [fastFootprintChunk_eq] using hc)

#print axioms goNatCap_eq_capCheck
#print axioms goNatCap_atLaunch
#print axioms fastFootprintChunk_eq
#print axioms footprintRight_of_fast_chunks

end LangtonsAnt.WidthTen
