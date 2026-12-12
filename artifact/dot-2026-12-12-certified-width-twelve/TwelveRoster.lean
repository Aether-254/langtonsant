import TwelveBuckets
import TwelveGate

/-!
# A vectorized, projected roster for span twelve

Each row stores a fixed suffix z (starting one column beyond the cut).
Seven 8192-bit lanes represent the leading column at west checkpoints
and at the six possible east entries into z. Pair transfers use guard
and pullback operations on all compatible leading columns at once.

A right launch may be excluded by the triangle gate, terminate outright,
return to its leading column, or discharge directly into a strictly
higher-ranked west checkpoint after dropping one or more columns.
-/

namespace LangtonsAnt.Twelve
open WidthTen (Outcome)

structure Row where
  z : Nat
  l : Lanes
  deriving Inhabited, Repr

def Fits (r : Row) (b : Nat) : Prop :=
  b >>> 13 = r.z ∧ r.l.w.testBit (b % 8192) = true

def Recognizes (D : Row → Prop) (b : Nat) : Prop := ∃ r, D r ∧ Fits r b

theorem fits_leading {a : Nat} {r : Row} (ha : a < 8192) (hl : r.l.w.testBit a = true) :
    Fits r (2^13*r.z+a) :=
  ⟨suffix_lead r.z ha,by rwa [low_lead _ ha]⟩

theorem tailRank_bound {z : Nat} (hz : z < 2^130) : tailRank z < 2^130 :=
  Nat.xor_lt_two_pow hz (by decide +kernel)

theorem bounded {D : Row → Prop} {b : Nat} (hd : ∀ r, D r → r.z < 2^130)
    (hb : Recognizes D b) : boardRank b < 2^143 ∧ b < 2^143 := by
  obtain ⟨r,hr,he,_⟩ := hb
  have hz := hd r hr
  have ht := tailRank_bound hz
  have hl := digitRank_bound (Nat.mod_lt b (by decide : 0<8192))
  unfold boardRank
  rw [he]
  rw [Nat.shiftRight_eq_div_pow] at he
  omega

abbrev VectorGate := Nat → Nat → Nat
abbrev Replay := Nat → Int → Outcome

def GateValid (v : VectorGate) : Prop :=
  ∀ {z h a}, a < 8192 → gate (2^13*z+a) h = true → (v z h).testBit a = true

def leftCheck (v : VectorGate) (r : Row) : Bool :=
  r.l.w == 0 || ports.all (fun e =>
    transfer (r.l.w &&& v r.z e.toNat) r.l e .east)

/-- Hint 15 verifies a gate exclusion. Hint 0 means a transfer through
the original leading column. An intermediate d retains the suffix after
dropping d−1 more columns, at a cut now d columns to the right. -/
def rightCheck (f : Replay) (r t : Row) (e : Int) (d : Nat) : Bool :=
  let A := r.l.east e
  if A = 0 then true
  else if d = 15 then !gate r.z e.toNat
  else match f r.z e with
  | .wall | .seed => true
  | .timeout => false
  | .west u y =>
      decide (tailRank r.z < tailRank t.z) &&
        if d = 0 then u == t.z && transfer A t.l y .west
        else
          let b := u >>> (13*(d-1))
          (b >>> 13 == t.z) && t.l.w.testBit (b % 8192)

structure Roster (D : Row → Prop) (v : VectorGate) (f : Replay) : Prop where
  start : Recognizes D 0
  bound : ∀ r, D r → r.z < 2^130
  left : ∀ r, D r → leftCheck v r = true
  right : ∀ r, D r → ∀ e ∈ ports, ∃ t d, D t ∧ rightCheck f r t e d = true

theorem leftCheck_sound {v : VectorGate} {r : Row} {a : Nat} {e : Int}
    (hv : GateValid v) (hc : leftCheck v r = true)
    (ha : a < 8192) (hw : r.l.w.testBit a = true) (he : e ∈ ports)
    (hg : gate (2^13*r.z+a) e.toNat = true) :
    ∃ S, S.testBit a = true ∧ transfer S r.l e .east = true := by
  have hn : r.l.w ≠ 0 := by intro h; simp [h] at hw
  simp only [leftCheck,Bool.or_eq_true,beq_iff_eq,hn,false_or] at hc
  exact ⟨_,by rw [Nat.testBit_and,hw,hv ha hg];rfl,List.all_eq_true.mp hc e he⟩

def Discharge (r t : Row) (e : Int) (d : Nat) (o : Outcome) : Prop :=
  match o with
  | .wall | .seed => True
  | .timeout => False
  | .west u y => tailRank r.z < tailRank t.z ∧
      ((u = t.z ∧ transfer (r.l.east e) t.l y .west = true) ∨
       Fits t (u >>> (13*(d-1))))

theorem rightCheck_sound {f : Replay} {r t : Row} {a d : Nat} {e : Int}
    (hc : rightCheck f r t e d = true) (he : (r.l.east e).testBit a = true)
    (hg : gate r.z e.toNat = true) :
    Discharge r t e d (f r.z e) := by
  have hn : r.l.east e ≠ 0 := by intro h; simp [h] at he
  simp only [rightCheck,hn,↓reduceIte] at hc
  by_cases hd : d=15
  · simp [hd,hg] at hc
  rw [ite_eq_right hd] at hc
  cases ho : f r.z e <;> rw [ho] at hc <;> simp only [Discharge] <;> try trivial
  · obtain ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp hc
    refine ⟨of_decide_eq_true hr,?_⟩
    split at hs
    · left; simpa only [Bool.and_eq_true,beq_iff_eq] using hs
    · right; simpa only [Bool.and_eq_true,beq_iff_eq,Fits] using hs

/-- A target hint packs a row number and a four-bit dispatch tag.
Both fields are checked, not assumed. -/
def rowCheck (v : VectorGate) (f : Replay) (n : Nat)
    (rows : Nat → Row) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  decide (r.z < 2^130) && leftCheck v r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && rightCheck f r (rows (h/16)) e (h%16))

def RowAt (rows : Nat → Row) (n : Nat) (r : Row) : Prop :=
  ∃ i, i < n ∧ rows i = r

def Span (p : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i = true

def scan (p : Nat → Bool) (lo count : Nat) : Bool :=
  (List.range count).all fun j => p (lo+j)

theorem Span.of_scan {p : Nat → Bool} {lo count : Nat} (h : scan p lo count = true) :
    Span p lo (lo+count) := by
  intro i hi hu
  have hh := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(i-lo)=i by omega] using hh

theorem Span.join {p : Nat → Bool} {lo mid hi : Nat}
    (hl : Span p lo mid) (hr : Span p mid hi) : Span p lo hi := by
  intro i hi hu
  by_cases hm : i < mid
  · exact hl i hi hm
  · exact hr i (by omega) hu

theorem roster_of_span {v : VectorGate} {f : Replay} {n : Nat}
    {rows : Nat → Row} {target : Nat → Int → Nat}
    (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 0 = true)
    (hc : Span (rowCheck v f n rows target) 0 n) :
    Roster (RowAt rows n) v f := by
  have h (i : Nat) (hi : i<n) :
      ((rows i).z < 2^130 ∧ leftCheck v (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        rightCheck f (rows i) (rows (target i e/16)) e (target i e%16) = true := by
    simpa only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
      hc i (Nat.zero_le _) hi
  refine ⟨⟨rows 0,⟨0,hn,rfl⟩,?_,?_⟩,?_,?_,?_⟩
  · simpa using hz.symm
  · exact h0
  · rintro _ ⟨i,hi,rfl⟩
    exact (h i hi).1.1
  · rintro _ ⟨i,hi,rfl⟩
    exact (h i hi).1.2
  · rintro _ ⟨i,hi,rfl⟩ e he
    obtain ⟨hj,hc'⟩ := (h i hi).2 e he
    exact ⟨_,_,⟨_,hj,rfl⟩,hc'⟩

#print axioms leftCheck_sound
#print axioms rightCheck_sound
#print axioms roster_of_span

end LangtonsAnt.Twelve
