import MeanKraft

/-!
# A variable-length code for crossing letters

Depth j of an east departure is odd. Its partner 2q−1−j is even,
so its smaller reflected depth r still determines j uniquely.
The symbol's binary code is q−1−r ones followed by a zero.
-/

namespace LangtonsAnt.DiagonalStrip.Mean
open S120 S120.Incidence DiagonalMultipleLanes TwoCellDiagonal EastExcursionReplay

variable {P m q i j e : Nat} {s : State} {B X : Int}

def nearEdge (q j : Nat) := min j (2*q-1-j)

theorem reflect_near (hj : j < 2*q) (ho : j%2 = 1) :
    nearEdge q j < q ∧ reflectOdd q (nearEdge q j) = j := by
  unfold reflectOdd nearEdge
  split <;> omega

def index (B h : Int) := (h-1-B).toNat

def ones (B : Int) (q : Nat) (h : Int) := q-1-nearEdge q (index B h)

def letter (B : Int) (q : Nat) (h : Int) : List Bool :=
  List.replicate (ones B q h) true ++ [false]

def encode (B : Int) (q : Nat) (hs : List Int) := hs.flatMap (letter B q)

def parse (B : Int) (q : Nat) : Nat → List Bool → List Int
  | _, [] => []
  | n, true :: bs => parse B q (n+1) bs
  | n, false :: bs => (B + reflectOdd q (q-1-n) + 1) :: parse B q 0 bs

theorem parse_unary (B : Int) (q n k : Nat) (bs : List Bool) :
    parse B q k (List.replicate n true ++ false :: bs) =
      (B + reflectOdd q (q-1-(k+n)) + 1) :: parse B q 0 bs := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, parse, ih, show k+1+n = k+(n+1) by omega]

def legal (B : Int) (q : Nat) (h : Int) : Prop :=
  B+1 ≤ h ∧ index B h < 2*q ∧ index B h % 2 = 1

theorem parse_letter {h : Int} (hl : legal B q h) (bs : List Bool) :
    parse B q 0 (letter B q h ++ bs) = h :: parse B q 0 bs := by
  obtain ⟨ha,hb,hc⟩ := hl
  obtain ⟨hr,he⟩ := reflect_near hb hc
  rw [letter, List.append_assoc, List.singleton_append, parse_unary, ones,
      show q-1-(0+(q-1-nearEdge q (index B h))) = nearEdge q (index B h) by omega, he]
  congr 1
  unfold index
  omega

theorem parse_encode {hs : List Int} (hl : ∀ h ∈ hs, legal B q h) (bs : List Bool) :
    parse B q 0 (encode B q hs ++ bs) = hs ++ parse B q 0 bs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change parse B q 0 ((letter B q h ++ encode B q hs) ++ bs) = _
    rw [List.append_assoc, parse_letter (hl h (by simp)), ih (fun x hx => hl x (by simp [hx]))]
    rfl

theorem Frame.dir_mod (f : Frame s m P q) (e : Nat) :
    (run s (e%P+1)).dir = (run s (e+1)).dir := by
  have hd (k : Nat) : (run s (P*k+(e%P+1))).dir = (run s (e%P+1)).dir := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show P*(k+1)+(e%P+1) = P*k+(e%P+1)+P by rw [Nat.mul_succ]; omega,
        (f.highway _ (by omega)).2, ih]
  have he := hd (e/P)
  rw [← Nat.add_assoc, Nat.div_add_mod] at he
  exact he.symm

theorem Frame.cross_phase (f : Frame s m P q) (he : Crossing X s e) :
    S120.east (readColor s) (e%P) = true ∧
      layer (wordPos (readColor s) (e%P)) = height s e - 1 := by
  refine ⟨?_, (f.frame_weight e).symm.trans (Fresh.crossing_facts (B := 0) he).2.2.1⟩
  unfold S120.east
  apply decide_eq_true
  rw [outDir, inDir, wordTrace_reads f.origin f.north]
  exact (f.dir_mod e).trans (crossing_pose he).2

theorem Frame.legal_crossing (f : Frame s m P q) (he : Crossing X s e) :
    legal (botLayer P (readColor s)) q (height s e) := by
  obtain ⟨ha,hb⟩ := f.cross_phase he
  have hc := east_even ha
  have hd := botLayer_le_layer (w := readColor s) (Nat.mod_lt e f.period)
  have hu := layer_le_topLayer (w := readColor s) (Nat.mod_lt e f.period)
  have hh := f.span
  have ho := f.odd.1
  unfold legal index
  omega

end LangtonsAnt.DiagonalStrip.Mean
