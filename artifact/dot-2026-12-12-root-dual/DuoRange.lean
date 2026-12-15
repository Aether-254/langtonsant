import AdaptiveCheck

/-!
# Two fixed sites on the online tape

One target is at the origin, the other can be any lattice site. A
query matching both counts only once. `span` computes twice the
coordinate difference without decoding either zig-zag coordinate.
-/

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside)

def toll (p q : Point) : Nat :=
  let x := (p.1-q.1).natAbs
  let y := (p.2-q.2).natAbs
  if x+y=1 then 134 else if x=1 ∧ y=1 then 105 else 60

def fee (X Y : Nat) : Nat :=
  if 2<X ∨ 2<Y ∨ X+Y=0 then 60 else if X=0 ∨ Y=0 then 134 else 105

def span (x y : Nat) :=
  if x%2=y%2 then (x-y)+(y-x) else x+y+1

def waitFor (X Y : Nat) (t : Tape) :=
  max (span t.x X - if t.d.horizontal then 0 else 1)
      (span t.y Y - if t.d.horizontal then 1 else 0)

def delay (X Y : Nat) (t : Tape) := min t.delay (waitFor X Y t)

def mark (X Y : Nat) (t : Tape) :=
  if t.x+t.y=0 ∨ t.x=X ∧ t.y=Y then 1 else 0

def elapsed (q : Point) (s : State) :=
  min (dist s.pos s.dir) (dist (s.pos.1-q.1,s.pos.2-q.2) s.dir)

def touch (q p : Point) : Nat := if p∈[O,q] then 1 else 0

variable {s : State} {t : Tape} {q p : Point} {n : Nat}

theorem fees (X Y : Nat) : 60≤fee X Y ∧ fee X Y≤134 := by
  unfold fee
  split
  · decide
  · split <;> decide

theorem fee_eq (q : Point) : fee (Tape.code q.1) (Tape.code q.2)=toll O q := by
  simp only [fee,toll,Tape.code]
  repeat' first | omega | split

theorem span_code (x y : Int) : span (Tape.code x) (Tape.code y)=2*(x-y).natAbs := by
  unfold span Tape.code
  repeat' first | omega | split

theorem mark_eq (h : t.Good s) (q : Point) :
    mark (Tape.code q.1) (Tape.code q.2) t = touch q s.pos := by
  have he : t.x=Tape.code q.1 ∧ t.y=Tape.code q.2 ↔ s.pos=q := by
    constructor
    · rintro ⟨hx,hy⟩
      apply Tape.key_injective
      rw [Tape.key,←h.1,←h.2.1,hx,hy]
      rfl
    · rintro rfl
      exact ⟨h.1,h.2.1⟩
  by_cases hh : s.pos=q
  · simp [mark,he,touch,hh]
  · simpa only [Tape.hit,mark,he,touch,tick,List.mem_cons,List.not_mem_nil,or_false,hh]
      using h.hit

theorem delay_eq (h : t.Good s) (q : Point) :
    delay (Tape.code q.1) (Tape.code q.2) t = elapsed q s := by
  rw [delay,h.delay]
  simp only [elapsed,waitFor,h.1,h.2.1,h.2.2.1,span_code,dist]

theorem elapsed_step (q : Point) (s : State) :
    elapsed q s ≤ elapsed q (step s)+1 := by
  have he := dist_step s
  have hu := dist_step (⟨fun _ => s.board s.pos,(s.pos.1-q.1,s.pos.2-q.2),s.dir⟩ : State)
  have hm (d : Direction) :
      move (s.pos.1-q.1,s.pos.2-q.2) d=((move s.pos d).1-q.1,(move s.pos d).2-q.2) := by
    cases d <;> simp [move,Prod.ext_iff] <;> omega
  simp only [step,hm] at hu
  unfold elapsed
  simp only [step] at he ⊢
  omega

theorem count_step (q : Point) (s : State) (n : Nat) :
    inside [O,q] s (n+1)=touch q s.pos+inside [O,q] (step s) n := by
  rw [inside,Mouth.tally_step,Nat.add_comm]
  by_cases h : s.pos∈[O,q] <;> simp [touch,h]

theorem before (h : n≤elapsed q s) : inside [O,q] s n=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hh : s.pos∉[O,q] := by
      intro he
      rcases List.mem_cons.mp he with he|he
      · simp [elapsed,dist,he,O] at h
      · have := List.mem_singleton.mp he
        simp [elapsed,dist,this] at h
    rw [count_step,ih (by have := elapsed_step q s;omega)]
    simp [touch,hh]

end LangtonsAnt.RangePower.Root.Duo
