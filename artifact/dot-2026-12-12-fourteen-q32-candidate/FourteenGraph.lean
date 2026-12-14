import FourteenMarks
import FourteenPattern

/-!
# Closure by local coverage of all admissible child launches

Each header describes a rectangle of low and high observation masks.
For every required child the checker either validates a terminal read
pattern on the actual visible suffix or points to a containing rectangle
with the correct visible suffix and affordable rank. No deduplication,
ordering or reachability property of the supplied table is trusted.
-/
namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0

structure Graph where
  low : Book
  high : Book
  lowMask : Nat → Nat
  highMask : Nat → Nat
  pattern : Nat → Pattern
  count : Nat
  header : Nat → Nat
  detail : Nat → Nat
  n : Nat
  first : Nat

def label (t : Nat) := t &&& 15
def lowId (t : Nat) := (t >>> 4) &&& 65535
def highId (t : Nat) := (t >>> 20) &&& 65535
def price (t : Nat) := (t >>> 36) &&& 63
def visible (t : Nat) := t >>> 42

def patternId (x : Nat) := x &&& 1048575
def lowMove (x : Nat) := (x >>> 20) &&& 65535
def highMove (x : Nat) := (x >>> 36) &&& 65535
def dropCount (x : Nat) := (x >>> 52) &&& 7
def stream (x : Nat) := x >>> 55

def finished (b a q : Nat) : Prop :=
  ∃ fuel, replay fuel b (entrance a) q=.seed ∨ replay fuel b (entrance a) q=.wall

def Graph.good (G : Graph) : Good := fun b a l r q =>
  (0<q ∧ finished b a q) ∨ ∃ i, i<G.n ∧
    visible (G.header i)=b ∧ label (G.header i)=a ∧ price (G.header i)≤q ∧
    (G.low.sets (lowId (G.header i))).testBit l=true ∧
    (G.high.sets (highId (G.header i))).testBit r=true

structure Prepared (G : Graph) : Prop where
  low : Checked false G.low
  high : Checked true G.high
  lowMarks : Range (markCheck G.low G.lowMask) 0 G.low.np
  highMarks : Range (markCheck G.high G.highMask) 0 G.high.np
  patterns : Range (fun i => (G.pattern i).valid) 0 G.count

def Graph.ack (G : Graph) (b q L R f tag : Nat) : Bool :=
  if tag<33554432 then
    let t := G.header tag
    tag<G.n && visible t == b && label t == f && price t ≤ q &&
    sub (bits G.low.sets (G.low.panel L) f) (G.low.sets (lowId t)) &&
    sub (bits G.high.sets (G.high.panel R) f) (G.high.sets (highId t))
  else
    let i := tag-33554432
    let t := G.pattern i
    i<G.count && (t.kind==0 || t.kind==15) && t.fits b (entrance f) q

def Graph.responses (G : Graph) (b q L R flags refs : Nat) : Bool :=
  eachRef (G.ack b q L R) 14 (G.lowMask L &&& G.highMask R &&& flags) refs

variable {G : Graph} {b a q L R f tag l r flags refs : Nat}

theorem Prepared.ack (P : Prepared G) (hq : 0<q)
    (A : G.ack b q L R f tag=true)
    (hl : frontier G.low.sets (G.low.panel L) f l)
    (hr : frontier G.high.sets (G.high.panel R) f r) :
    G.good b f l r q := by
  unfold Graph.ack at A
  split at A
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at A
    obtain ⟨⟨⟨⟨⟨hi,hb⟩,ha⟩,hp⟩,hs⟩,ht⟩ := A
    exact Or.inr ⟨tag,hi,hb,ha,hp,sub_sound hs hl.2.2,sub_sound ht hr.2.2⟩
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at A
    obtain ⟨⟨hi,hk⟩,hf⟩ := A
    exact Or.inl ⟨hq,Pattern.done (P.patterns _ (by omega) hi) hf hk⟩

theorem Prepared.responses (P : Prepared G) (hq : 0<q) (hi : L<G.low.np)
    (hj : R<G.high.np) (A : G.responses b q L R flags refs=true)
    (h : flags.testBit f=true) (hl : frontier G.low.sets (G.low.panel L) f l)
    (hr : frontier G.high.sets (G.high.panel R) f r) :
    G.good b f l r q := by
  have hf : (G.lowMask L &&& G.highMask R &&& flags).testBit f=true := by
    simp only [Nat.testBit_and,marked P.lowMarks hi hl,marked P.highMarks hj hr,h]
    rfl
  obtain ⟨j,ha⟩ := eachRef_sound A f hf
  exact P.ack hq ha hl hr

end LangtonsAnt.Fourteen.Table
