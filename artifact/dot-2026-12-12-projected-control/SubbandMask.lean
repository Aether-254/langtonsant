import TenClassification

/-!
# Exact projection of a packed wide half-strip onto an eleven-level seed

Widths below are **strides**, i.e. the number of levels, not a span.
For example the first unclassified aligned span twelve uses stride 13.
An exterior bit in either omitted rim is deliberately ignored, even far
to the east of the current position. No high-column cutoff is assumed.
-/

namespace LangtonsAnt.Subband
open WidthTen (AtSeed seedBits)

def Mask (w : Nat) (X B : Int) (a : Board) (b : Nat) : Prop :=
  ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p < B+w →
    a p = b.testBit (w*(p.1-X).toNat + (weight p-B).toNat)

def takeColumns (w δ : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b =>
    ((b >>> δ) % (2^11)) ||| (takeColumns w δ n (b >>> w) <<< 11)

def project (w δ b : Nat) := takeColumns w δ (b.log2 / w + 1) b

theorem take_bit {n b : Nat} (w δ i h : Nat) (hh : h < 11) (hb : b < 2^(w*n)) :
    (takeColumns w δ n b).testBit (11*i+h) = b.testBit (w*i+δ+h) := by
  induction n generalizing b i with
  | zero =>
    have h0 : b = 0 := by simp at hb; omega
    simp [h0,takeColumns]
  | succ n ih =>
    rw [takeColumns,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,decide_eq_true hh,
        decide_eq_false (by omega : ¬h ≥ 11),Bool.true_and,Bool.false_and,Bool.or_false,
        Nat.testBit_shiftRight]
    | succ i =>
      have hb' : b >>> w < 2^(w*n) := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),←Nat.pow_add,←Nat.mul_succ]
        exact hb
      rw [decide_eq_false (by omega : ¬11*(i+1)+h < 11),
        decide_eq_true (by omega : 11*(i+1)+h ≥ 11),Bool.false_and,Bool.false_or,
        Bool.true_and,show 11*(i+1)+h-11 = 11*i+h by omega,ih _ hb',
        Nat.testBit_shiftRight,Nat.mul_succ w]
      congr 1
      omega

theorem project_bit {w : Nat} (hw : 0 < w) (δ b i h : Nat) (hh : h < 11) :
    (project w δ b).testBit (11*i+h) = b.testBit (w*i+δ+h) := by
  refine take_bit w δ i h hh ?_
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ]
  have := Nat.mod_add_div b.log2 w
  have := Nat.mod_lt b.log2 hw
  omega

variable {w b : Nat} {X B Y : Int} {a : Board} {s : State}

theorem Mask.shift (hm : Mask w X B a b) (h : X ≤ Y) :
    Mask w Y B a (b >>> (w*(Y-X).toNat)) := by
  intro p hx hl hu
  rw [Nat.testBit_shiftRight,hm p (by omega) hl hu,←Nat.add_assoc,←Nat.mul_add,
    show (Y-X).toNat+(p.1-Y).toNat = (p.1-X).toNat by omega]

theorem Mask.project_eleven {δ : Nat} (hm : Mask w X B a b) (hδ : δ+11 ≤ w) :
    WidthTen.CellMask X (B+δ) a (project w δ b) := by
  intro p hx hl hu
  rw [hm p hx (by omega) (by omega),project_bit (by omega) δ _ _ _ (by omega)]
  congr 1
  omega

theorem Mask.unique {c : Nat} (hw : 0 < w)
    (hm : Mask w X B a b) (hn : Mask w X B a c) : b = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hq : (0:Int) ≤ ((j/w:Nat):Int) := Int.natCast_nonneg _
  let p : Point := (X+(j/w:Nat),B+(j%w:Nat)-(X+(j/w:Nat)))
  have hx : X ≤ p.1 := by dsimp [p]; omega
  have hl : B ≤ weight p := by dsimp [p,weight]; omega
  have hu : weight p < B+w := by
    dsimp [p,weight]
    have := Nat.mod_lt j hw
    omega
  have he := (hm _ hx hl hu).symm.trans (hn _ hx hl hu)
  have hpos : (p.1-X).toNat = j/w := by dsimp [p]; omega
  have hwt : (weight p-B).toNat = j%w := by dsimp [p,weight]; omega
  rwa [hpos,hwt,Nat.div_add_mod] at he

theorem Mask.west {p : Point} (hm : Mask w X B a b) (hp : p.1 < X) :
    Mask w X B (flip a p) b := by
  intro q hx hl hu
  rw [flip_other _ (show q ≠ p by intro he; subst q; omega)]
  exact hm _ hx hl hu

private theorem split_index {i j h k : Nat} (hs : h < w) (ht : k < w)
    (he : w*i+h = w*j+k) : i=j ∧ h=k := by
  have hij : i = j := by
    by_cases h1 : i < j
    · have := Nat.mul_le_mul_left w (show i+1 ≤ j by omega)
      rw [Nat.mul_succ] at this
      omega
    by_cases h2 : j < i
    · have := Nat.mul_le_mul_left w (show j+1 ≤ i by omega)
      rw [Nat.mul_succ] at this
      omega
    omega
  subst i
  exact ⟨rfl,by omega⟩

theorem Mask.flip_at {p : Point} (hm : Mask w X B a b)
    (hx : X ≤ p.1) (hl : B ≤ weight p) (hu : weight p < B+w) :
    Mask w X B (flip a p) (b ^^^ 2^(w*(p.1-X).toNat+(weight p-B).toNat)) := by
  intro q hq hlo hhi
  rw [Nat.testBit_xor,Nat.testBit_two_pow,← hm q hq hlo hhi]
  by_cases he : q=p
  · subst q; simp
  · have hn : w*(p.1-X).toNat+(weight p-B).toNat ≠
        w*(q.1-X).toNat+(weight q-B).toNat := by
      intro e
      obtain ⟨h1,h2⟩ := split_index (w:=w) (h:=(weight p-B).toNat)
        (k:=(weight q-B).toNat) (by omega) (by omega) e
      apply he
      unfold weight at *
      apply Prod.ext <;> omega
    simp [flip_other _ he,hn]

/-- A gate at relative position (x,h). It is safe to ignore every
nonselected transverse level, even infinitely many columns ahead. -/
def gate (w b x : Nat) (h : Int) (d : Direction) : Bool :=
  decide (d = .east ∧ 2 ≤ h ∧ (h-2).toNat+11 ≤ w) &&
    project w (h-2).toNat (b >>> (w*x)) == seedBits

def Embedded (w : Nat) (B : Int) (s : State) : Prop :=
  ∃ δ : Nat, δ+11 ≤ w ∧ AtSeed (B+δ) s

theorem gate_iff (hm : Mask w X B s.board b) (hx : X ≤ s.pos.1) :
    gate w b (s.pos.1-X).toNat (weight s.pos-B) s.dir = true ↔ Embedded w B s := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨hd,hh,hδ⟩,hp⟩
    have m := (hm.shift hx).project_eleven hδ
    rw [hp] at m
    exact ⟨_,hδ,by omega,hd,m⟩
  · rintro ⟨δ,hδ,hw,hd,hmask⟩
    rw [show (weight s.pos-B-2).toNat=δ by omega]
    exact ⟨⟨hd,by omega,hδ⟩,((hm.shift hx).project_eleven hδ).unique hmask⟩

theorem embedded_standard (h : Embedded w B s) :
    ∃ T, StandardHighwayFrom s T (2,-2) := by
  obtain ⟨_,_,hy,hd,hb⟩ := h
  exact WidthTen.canonical_seed rfl hy hd hb

theorem gate_standard (hm : Mask w X B s.board b) (hx : X ≤ s.pos.1)
    (hg : gate w b (s.pos.1-X).toNat (weight s.pos-B) s.dir = true) :
    ∃ T, StandardHighwayFrom s T (2,-2) :=
  embedded_standard ((gate_iff hm hx).mp hg)

theorem aligned_twelve (ha : (B+1)%2 = axisParity s) :
    Embedded 13 B s ↔ AtSeed B s ∨ AtSeed (B+2) s := by
  constructor
  · rintro ⟨δ,hδ,hs⟩
    have hw := hs.1
    unfold axisParity at ha
    rw [hs.2.1] at ha
    change (B+1)%2 = (weight s.pos + 1)%2 at ha
    rcases (show δ=0 ∨ δ=2 by omega) with rfl | rfl
    · exact Or.inl (by simpa using hs)
    · exact Or.inr hs
  · rintro (h|h)
    · exact ⟨0,by decide,by simpa using h⟩
    · exact ⟨2,by decide,h⟩

/-- A high black bit in an omitted rim is harmless, while a high bit
inside the chosen subband is detected. These test both aligned offsets. -/
theorem gate_examples :
    gate 13 0x20000000000000c007802d01bc0aa065a 0 2 .east = true ∧
    gate 13 0x20020000000000c007802d01bc0aa065a 0 2 .east = false ∧
    gate 13 0x20000000003001e00b406f02a81968 0 4 .east = true ∧
    gate 13 0xa0000000003001e00b406f02a81968 0 4 .east = false := by
  decide +kernel

#print axioms gate_examples
#print axioms project_bit
#print axioms Mask.project_eleven
#print axioms Mask.flip_at
#print axioms gate_iff
#print axioms gate_standard
#print axioms aligned_twelve

end LangtonsAnt.Subband
