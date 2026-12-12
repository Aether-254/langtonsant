import LangtonsAnt

/-!
# Western triangle for aligned span twelve

The ten cells west of x=0, above the floor x+y=0, and at y≤4
form a finite open transducer. Its two inputs are the west and south
entries. We keep 471 exterior masks together with 4741 reachable
interior pose/mask combinations (overapproximations suffice). The
tables below are just witnesses, checked by the kernel.
-/
namespace LangtonsAnt.Twelve

def inside (p : Point) : Bool := decide (p.1 < 0 ∧ p.2 ≤ 4 ∧ 0 ≤ weight p)

def index (p : Point) : Nat :=
  (if p.2=1 then 0 else if p.2=2 then 1 else if p.2=3 then 3 else 6) + (weight p).toNat

def extMasks : Nat := 0xef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0aef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2b
def exitTwo : Nat := 0xac8caaa0ae08ae2a8c00aa0008002a00ac8ca0a0ae08aeaa8c8ca0a00808aa2aac8cae200a08aa020000000000000000ac8caea0ae08ae2a8c8ca02008082a02ac8ca8a0ae08aeaa8c00a0000800aa00ac8ca2a0ae08aeaa8c8ca0a00808aaaaac8cac202a08aa2200008c0000000800ac8ca8a0ae08aeaa8c8ca0200808aa22
def exitFour : Nat := 0xef08efaf0000af000800af0000002b00ef08efafc000af8c0808afaf000000002b08af2b0000af080000080000000800ef08efaf0000ef080808af2b00000808ef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0a

def liveAt : Nat → Direction → Nat
  | 0, .west => 0xef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0aef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2b
  | 1, .west => 0x800f800f0c0f0f00000f000c000f0000800a880f8c0f8f000000000c0c0f0f00000f080f0c0f0b000008000000080000800f880f0c0f8f000008080c0c0f0b00800c800f8c0f8f000000000c000f0000800b880f8c0f8f000000000c0c0f0f000000000f0c0f0b0000000000000c00008000800f8c0f8f000000000c0c0f0b0
  | 2, .north => 0x8a088a0a0a000a0208000a00000002008a088a0a8a008a0a08080a0a00000a020a080a0200000a0000000000000000008a088a0a0a008a0208080a02000002008a088a0a8a008a0a08000a0000000a008a088a0a8a008a0a08080a0a00000a0a0a080a0202000a0200000800000000008a088a0a8a008a0a08080a0200000a02
  | 2, .south => 0xc0c0af00ef8cefafc000af008c00af00c0c00a08ef8cefafc0c000008c8cafafc0c0ef08af8caf2b0000080000000800c0c0ef08ef8cefafc0c008088c8caf2bc0c08c00ef8cefafc00000008c00af00c0c02b08ef8cefafc0c000008c8cafafc0c0c000af8caf2b0000c00000008c00c0c08000ef8cefafc0c000008c8caf2b
  | 3, .west => 0xc0000000000000000000af2b0000af0ac0000800000008000000efaf0000efafc000af000000af000000efaf0000efafc000afaf0000afaf0000000000000000c0000000000000000000af2b0000af2bc0008c00000008000000af2b0000af00c0002b000000af000000efaf0000af8cc000af2b000000000000
  | 4, .north => 0xc000c000c0c00000c0000000c00000008000c000c0c0000000000000c0c00000c000c000c0c000000000000000000000c000c000c0c0000000000000c0c000000000c000c0c0000000000000c0000000c000c000c0c0000000000000c0c000000000c000c0c0000000000000000000000000c000c0c0000000000000c0c0
  | 4, .south => 0xaf000000af000000af000000af000000af8caf2b0a08af0a0000080000000800ef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf0000008c0000002b00000000000000af8caf2b2b08af2b00008c0000000800af08af2bc000af0008002b00c000af00ef08efaf8000af8c0808af2b00000000
  | 5, .east => 0xc000af00c0c0af00c000af00c000af008000af8cc0c00a0800000000c0c00000c000ef8cc0c0ef0800008c0000000800c000ef8cc0c0ef0800008c8cc0c008080000af00c0c08c0000002b00c0000000c000af8cc0c02b0800000000c0c000000000af08c0c0c000000008000000c0000000ef08c0c0800000000808c0c00000
  | 5, .west => 0xef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0aef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2b
  | 6, .west => 0xef8cefafef08efaf8c8cafaf0808af2b00000000000000000000000000000000ef8cefafaf08ef2b8c8caf2b08082b0aaf000000af0000000000000000000000ef8cefafef08efaf8c8cafaf0808afaf00000000000000000000000000000000ef8cefafef08efaf8c8caf2b0808af2b2b000000000000000000000000000000
  | 7, .north => 0x2b0000000a0000000000000000000000af000000af0000000000000000000000af000000af000000af000000af000000000000000000000000000000000000002b0000002b00000000000000000000002b000000000000000000000000000000af0000008c0000002b00000000000000
  | 7, .south => 0xef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0aef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2b
  | 8, .east => 0x2b0000000a0000000000000000000000ef8cefafaf08af2b8c00af0008002b00af000000af000000af000000af000000af8caf2b0a08af0a00000800000008002b0000002b0000000000000000000000ef8cefafef08efaf8c00af000800af00af0000008c0000002b00000000000000af8caf2b2b08af2b00008c0000000800
  | 8, .west => 0xef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2baf08af2bc000af0008002b00c000af00ef08efaf8000af8c0808af2b000000000a08af0ac000ef8c0000080000008c00af08ef2bc000ef8c08082b0a00008c8c
  | 9, .north => 0xaf08af2bc000af0008002b00c000af00ef08efaf8000af8c0808af2b000000000a08af0ac000ef8c0000080000008c00af08ef2bc000ef8c08082b0a00008c8cef08efaf0000af000800af0000002b00ef08efafc000af8c0808afaf000000002b08af2b0000af080000080000000800ef08efaf0000ef080808af2b00000808
  | 9, .south => 0xef8cefafaf08af2b8c00af0008002b00ef8cefafef08efaf8c8cafaf0808af2baf8caf2b0a08af0a0000080000000800ef8cefafaf08ef2b8c8caf2b08082b0aef8cefafef08efaf8c00af000800af00ef8cefafef08efaf8c8cafaf0808afafaf8caf2b2b08af2b00008c0000000800ef8cefafef08efaf8c8caf2b0808af2b
  | _, _ => 0

def permits (p : Point) (d : Direction) : Nat :=
  if inside p then liveAt (index p) d
  else if p = (0,2) ∧ d = .east then exitTwo
  else if p = (0,4) ∧ d = .east then exitFour
  else extMasks

def nextOK (p : Point) (d : Direction) (m : Nat) : Bool :=
  let i := index p
  let v := turn (m.testBit i) d
  let q := move p v
  !(liveAt i d).testBit m || decide (weight q < 0) || (permits q v).testBit (m ^^^ 2^i)

def closedAt (p : Point) (d : Direction) : Bool :=
  (List.range 1024).all (nextOK p d)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def points : List Point := [(-1,1),(-2,2),(-1,2),(-3,3),(-2,3),(-1,3),(-4,4),(-3,4),(-2,4),(-1,4)]
def dirs : List Direction := [.east,.north,.west,.south]
def good (p : Point) : Bool := dirs.all (closedAt p)

private theorem checked0 : good (-1,1) = true := by decide +kernel
private theorem checked1 : good (-2,2) = true := by decide +kernel
private theorem checked2 : good (-1,2) = true := by decide +kernel
private theorem checked3 : good (-3,3) = true := by decide +kernel
private theorem checked4 : good (-2,3) = true := by decide +kernel
private theorem checked5 : good (-1,3) = true := by decide +kernel
private theorem checked6 : good (-4,4) = true := by decide +kernel
private theorem checked7 : good (-3,4) = true := by decide +kernel
private theorem checked8 : good (-2,4) = true := by decide +kernel
private theorem checked9 : good (-1,4) = true := by decide +kernel
private theorem checked : points.all good = true := by
  simp only [points,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,Bool.and_true]

theorem inside_points {p : Point} (hi : inside p = true) : p ∈ points := by
  obtain ⟨x,y⟩ := p
  replace hi := of_decide_eq_true hi
  simp [weight] at hi
  simp [points]
  omega

theorem index_bound {p : Point} (hi : inside p = true) : index p < 10 := by
  replace hi := of_decide_eq_true hi
  unfold weight at hi
  unfold index weight
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem index_unique {p q : Point} (hp : inside p = true) (hq : inside q = true)
    (he : index p = index q) : p=q := by
  replace hp := of_decide_eq_true hp
  replace hq := of_decide_eq_true hq
  unfold weight at hp hq
  unfold index weight at he
  apply Prod.ext <;> (repeat' first | omega | split at he)

theorem permits_next {p : Point} {d : Direction} {m : Nat}
    (hi : inside p = true) (hm : m < 1024) (hl : (permits p d).testBit m = true)
    (hs : 0 ≤ weight (move p (turn (m.testBit (index p)) d))) :
    (permits (move p (turn (m.testBit (index p)) d))
      (turn (m.testBit (index p)) d)).testBit (m ^^^ 2^(index p)) = true := by
  have hc := List.all_eq_true.mp checked p (inside_points hi)
  have hd : d ∈ dirs := by cases d <;> simp [dirs]
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc d hd) m (List.mem_range.mpr hm)
  simp only [permits,hi,↓reduceIte] at hl
  simpa only [nextOK,hl,Bool.not_true,Bool.false_or,decide_eq_false (Int.not_lt.mpr hs)]
    using h

private theorem mono {a b i : Nat} (h : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have he := congrArg (fun q : Nat => q.testBit i) h
  simpa only [Nat.testBit_and,ha,Bool.true_and] using he

theorem outer_permits {p : Point} {d : Direction} {m : Nat}
    (hi : inside p = false) (hl : (permits p d).testBit m = true) :
    extMasks.testBit m = true := by
  simp only [permits,hi,Bool.false_eq_true,↓reduceIte] at hl
  split at hl
  · exact mono (by decide +kernel : exitTwo &&& extMasks = exitTwo) hl
  split at hl
  · exact mono (by decide +kernel : exitFour &&& extMasks = exitFour) hl
  exact hl

/-- The only genuine incoming points are two west and two south ports. -/
theorem enter_permits {p : Point} {d : Direction} {m : Nat}
    (hi : inside p = false) (hf : 0 ≤ weight p)
    (ha : (weight (move p d) + if d.horizontal then 1 else 0) % 2 = 1)
    (hl : extMasks.testBit m = true) : (permits (move p d) d).testBit m = true := by
  have ho : ¬(p.1 < 0 ∧ p.2 ≤ 4 ∧ 0 ≤ weight p) := of_decide_eq_false hi
  by_cases ht : inside (move p d) = true
  · have ht' := of_decide_eq_true ht
    have hin : (move p d = (-1,1) ∧ d = .west) ∨ (move p d = (-1,3) ∧ d = .west) ∨
        (move p d = (-3,4) ∧ d = .south) ∨ (move p d = (-1,4) ∧ d = .south) := by
      cases d <;> simp [move,Direction.horizontal,weight] at ho hf ha ht' ⊢ <;> omega
    rcases hin with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ <;>
      rw [h,h'] <;> exact mono (by decide +kernel) hl
  · have hn : ¬(move p d = (0,2) ∧ d = .east) ∧ ¬(move p d = (0,4) ∧ d = .east) := by
      cases d <;> simp [weight,move] at ho hf ⊢ <;> omega
    simp only [permits,ht,hn.1,hn.2,↓reduceIte]
    exact hl

#print axioms permits_next
#print axioms enter_permits
end LangtonsAnt.Twelve
