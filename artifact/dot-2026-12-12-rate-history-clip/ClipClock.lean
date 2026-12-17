import ClipAdvance

/-!
# Mass saturation of a repeating observer clock
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

open Cost

/-- The observer's untagged clock repeats, not necessarily primitively. -/
def Clock (s : State) (z : Box) (T P : Nat) :=
  ∀ t≥T, bit s z (t+P)=bit s z t

variable {s : State} {v : Point} {z : Box} {T P t : Nat}

theorem Clock.tally_repeat (h : Clock s z T P) (ht : T≤t) (n : Nat) :
    tally s z (t+P) n=tally s z t n := by
  have he : (fun i => bit s z (t+P+i))=(fun i => bit s z (t+i)) := by
    funext i;rw [Nat.add_right_comm,h _ (by omega)]
  unfold tally;rw [he]

theorem Clock.tally_mul (h : Clock s z T P) (ht : T≤t) (k n : Nat) :
    tally s z (t+P*k) n=tally s z t n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h.tally_repeat (by omega),ih]

theorem Clock.saturates (h : Clock s z T P)
    (hh : HighwayFrom s T P v) (hp : 0<P) (ht : T≤t) :
    tally s z t P=mass v := by
  obtain ⟨U,_,_,he⟩ := event_schedule hh z.a z.b z.c z.d
  have hu := Nat.le_mul_of_pos_left U hp
  have hg := he (t+P*U) (by omega) 1
  rw [Nat.mul_one,Nat.one_mul] at hg
  rw [←h.tally_mul ht U P]
  exact hg

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Clock.tally_repeat
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Clock.tally_mul
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip.Clock.saturates
