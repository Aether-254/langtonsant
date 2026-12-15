import BookClock

/-!
# Charge each fresh key once to a proposed covering list

No assumption on the size of the initially black support occurs
here. The list may include duplicates or sites never visited.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

def Known (t : Tape) (p : Point) := t.known.testBit (Tape.key p)=true

def Charged (A : List Point) (k : Nat) (t : Tape) :=
  k≤Cone.count A (Known t)

variable {s : State} {t : Tape} {A : List Point} {k : Nat}

theorem lit_iff (hg : t.Good s) : lit t=true ↔ Known t s.pos := by
  rw [lit,hg.1,hg.2.1]
  rfl

theorem shade_eq (hg : t.Good s) (h : lit t=true) : shade t=s.board s.pos := by
  rw [shade,hg.1,hg.2.1]
  exact hg.2.2.2 _ ((lit_iff hg).mp h)

theorem Charged.boot (ho : O∈A) : Charged A 1 Profile.white := by
  apply Nat.le_trans (Cone.one ho)
  exact Cone.mono A (fun p he => by rw [he];rfl)

theorem Charged.bound (hc : Charged A k t) : k≤A.length :=
  Nat.le_trans hc (List.length_filter_le _ _)

theorem Known.next {p : Point} (h : Known t p) (b : Bool) :
    Known (t.advance b) p := by
  simp only [Known,Tape.advance,Nat.testBit_or]
  rw [Bool.or_eq_true]
  exact Or.inl h

theorem now (hg : t.Good s) (b : Bool) : Known (t.advance b) s.pos := by
  simp only [Known,Tape.advance,Nat.testBit_or,hg.1,hg.2.1]
  rw [Bool.or_eq_true]
  right
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  exact decide_eq_true rfl

theorem Charged.keep (hc : Charged A k t) (b : Bool) :
    Charged A k (t.advance b) :=
  Nat.le_trans hc (Cone.mono A (fun _ h => h.next b))

theorem Charged.new (hc : Charged A k t) (hg : t.Good s)
    (hl : ¬ lit t=true) (hp : s.pos∈A) (b : Bool) :
    Charged A (k+1) (t.advance b) :=
  Nat.le_trans (Nat.add_le_add_right hc 1) (Cone.cost hp (now hg b)
    (fun h => hl ((lit_iff hg).mpr h)) (fun _ h => h.next b))

end LangtonsAnt.RangePower.Root.TraceBook
