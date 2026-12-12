import TenRosterDict

/-!
South-facing detector in reflected coordinates. The even lane numbers in
`WidthTen` are retained as indices; lane i now denotes *height i−1*.
The first column carries actual colours. The eastern suffix stores colour
complements, so that its untouched black tail has finite encoding.
-/
namespace LangtonsAnt.Oblique.Mirror
open WidthTen

def passBucket (S : Nat) (L : Lanes) (y : Int) (d : Direction) (u v : Bool) : Bool :=
  let j := y + dy (turn u d)
  let e := turn v (turn u d)
  let z := j + dy e
  if j < 0 ∨ 10 < j ∨ z < 0 ∨ 10 < z then true
  else bucket S (L.target e (z+1)) y.toNat j.toNat u v

def pass (S : Nat) (L : Lanes) (y : Int) (d : Direction) : Bool :=
  passBucket S L y d false false && passBucket S L y d false true &&
  passBucket S L y d true false && passBucket S L y d true true

theorem pass_cases {S : Nat} {L : Lanes} {y : Int} {d : Direction}
    (h : pass S L y d = true) (u v : Bool) : passBucket S L y d u v = true := by
  simp only [pass,Bool.and_eq_true] at h
  cases u <;> cases v
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem pass_sound {S a : Nat} {L : Lanes} {y : Int} {d : Direction}
    (h : pass S L y d = true) (hA : S.testBit a = true) (ha : a < 2048)
    (hy : 0 ≤ y ∧ y ≤ 10)
    (hv : 0 ≤ y + dy (turn (a.testBit y.toNat) d) ∧ y + dy (turn (a.testBit y.toNat) d) ≤ 10)
    (hz : 0 ≤ (pairStep a y d).2.1 ∧ (pairStep a y d).2.1 ≤ 10) :
    let r := pairStep a y d
    r.1 < 2048 ∧ (L.target r.2.2 (r.2.1+1)).testBit r.1 = true := by
  let i := y.toNat
  let u := a.testBit i
  let j := y + dy (turn u d)
  let v := a.testBit j.toNat
  let e := turn v (turn u d)
  change 0 ≤ j ∧ j ≤ 10 at hv
  change 0 ≤ j + dy e ∧ j + dy e ≤ 10 at hz
  have hij : i ≠ j.toNat := by
    have hh : dy (turn u d) = -1 ∨ dy (turn u d) = 1 := by cases turn u d <;> simp [dy]
    have : j = y + dy (turn u d) := rfl
    dsimp only [i]
    omega
  have htest := pass_cases h u v
  change (if j < 0 ∨ 10 < j ∨ j + dy e < 0 ∨ 10 < j + dy e then true
    else bucket S (L.target e (j+dy e+1)) i j.toNat u v) = true at htest
  rw [ite_eq_right (by omega)] at htest
  constructor
  · have hi : i < 11 := by dsimp [i]; omega
    have hj : j.toNat < 11 := by omega
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n := 11) ha (Nat.pow_lt_pow_right (by decide) hi))
      (Nat.pow_lt_pow_right (by decide) hj)
  · exact bucket_sound htest hij ha hA rfl rfl


/-- A recurring reflected east seed, expressed in complemented columns. -/
def pattern : Nat := 1695 + 1422 * 2^11 + 1992 * 2^22 + 1632 * 2^33

def shift (n : Nat) (pos : Bool) := if pos then n+1 else n-1
def outside (H : Nat) := H == 0 || 12 ≤ H
def hit (b X H : Nat) (east : Bool) :=
  H == 8 && east && (b >>> (11*(X-1))) == pattern

/-- Both coordinates are one-based. A call beyond the witnessed part
of the strip fails, even before testing the local height bound. -/
def replay : Nat → Nat → Nat → Nat → Bool → Outcome
  | k, b, X, H, east =>
    if 11 < X then .timeout
    else if outside H then .wall
    else if X == 0 then .west b ((H:Int)-1)
    else if hit b X H east then .seed
    else match k with
    | 0 => .timeout
    | k+1 =>
      let a := 11*(X-1)
      let i := a+H-1
      let up := b.testBit i != east
      let M := shift H up
      if outside M then .wall
      else
        let j := a+M-1
        let right := b.testBit j == up
        replay k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (shift X right) (shift M right) right

def left (r : Row) : Bool :=
  r.l.w == 0 || launches.all (fun y => pass r.l.w r.l (y-1) .east)

def right (k : Nat) (r t : Row) (y : Int) : Bool :=
  if r.l.east y = 0 then true
  else match replay k r.z 1 y.toNat true with
  | .wall | .seed => true
  | .timeout => false
  | .west z' h => z' == t.z && pass (r.l.east y) t.l h .west

def checkRow (n k : Nat) (rows : Nat → Row) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  left (rows i) && launches.all (fun y =>
    decide (target i y < n) && right k (rows i) (rows (target i y)) y)

structure Table (D : Row → Prop) : Prop where
  start : ∃ r, D r ∧ r.z = 0 ∧ r.l.w.testBit 2047 = true
  inwards : ∀ r, D r → left r = true
  outwards : ∀ r, D r → ∀ y ∈ launches, ∃ k t, D t ∧ right k r t y = true

/-- One independently checkable chunk; the last one can contain padding.
Target accesses still refer to the full row function, and their returned
states are checked by the original semantics. -/
def checkChunk (chunkSize n k : Nat) (rows : Nat → Row) (target : Nat → Int → Nat)
    (chunk : Nat) : Bool :=
  (List.range chunkSize).all fun off =>
    let i := chunk * chunkSize + off
    if i < n then checkRow n k rows target i else true

theorem extract {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w)
    (hc : ∀ j < (n+w-1)/w, checkChunk w n k rows target j = true)
    {i : Nat} (hi : i < n) :
    checkRow n k rows target i = true := by
  let j := i/w
  let off := i%w
  have hj : j < (n+w-1)/w := by
    dsimp [j]
    have h := Nat.mod_lt i hw
    have hh := Nat.div_add_mod i w
    apply (Nat.lt_div_iff_mul_lt (by omega : 0 < w)).2
    rw [Nat.mul_comm]
    omega
  have ho : off < w := Nat.mod_lt _ hw
  have h := hc j hj
  simp only [checkChunk,List.all_eq_true,List.mem_range] at h
  have hd := h off ho
  have he : j*w+off = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i w
  rw [he,ite_eq_left hi] at hd
  exact hd


theorem certify {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w) (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 2047 = true)
    (hc : ∀ j < (n+w-1)/w, checkChunk w n k rows target j = true) :
    Table (RowAt rows n) := by
  refine ⟨⟨rows 0,⟨0,hn,rfl⟩,hz,h0⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    have he := extract hw hc hi
    exact (Bool.and_eq_true _ _ |>.mp he).1
  · rintro _ ⟨i,hi,rfl⟩ y hy
    have he := extract hw hc hi
    simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
    obtain ⟨hj,hr⟩ := he.2 y hy
    exact ⟨k,rows (target i y),⟨_,hj,rfl⟩,hr⟩


/-- Split the kernel computation into equal adjacent intervals. Only the
obligations are split: both halves still access the entire row table. -/
theorem checkChunk_join {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    {j : Nat} (hl : checkChunk w n k rows target (2*j) = true)
    (hr : checkChunk w n k rows target (2*j+1) = true) :
    checkChunk (w+w) n k rows target j = true := by
  simp only [checkChunk, List.all_eq_true, List.mem_range] at *
  intro off hoff
  by_cases h : off < w
  · have he : 2*j*w + off = j*(w+w) + off := by rw [Nat.mul_add, Nat.mul_assoc]; omega
    rw [← he]
    exact hl off h
  · have he : (2*j+1)*w + (off-w) = j*(w+w) + off := by
      rw [Nat.succ_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    rw [← he]
    exact hr (off-w) (by omega)


#print axioms certify
#print axioms pass_sound
end LangtonsAnt.Oblique.Mirror
