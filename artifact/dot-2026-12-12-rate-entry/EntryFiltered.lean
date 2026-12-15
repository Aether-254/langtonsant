import EntryFollow

/-!
# From a ten-tick pause to an axis-independent landing constraint

Continue the two-entry calculation without introducing a third
entry or assuming that the tail already translates.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

def allowed (n : Nat) : List (List Bool × Int) :=
  if n=10 then [(uniqueTen,1)] else permitted

def Pattern (s : State) (n : Nat) : Prop :=
  arrival s n ∈ allowed n ∧ reads (run s n) 4=suffix

theorem rotated (s : State) (r : Direction) (n : Nat) :
    Pattern (rotateState r s) n ↔ Pattern s n := by
  unfold Pattern
  rw [arrival_rotate,rotate_run]
  have he := congrArg Prod.fst (arrival_rotate (run s n) r 4)
  change reads (rotateState r (run s n)) 4=reads (run s n) 4 at he
  rw [he]

variable {s : State} {a b : Int} {t n : Nat}

def QuietAfter (s : State) (a b : Int) (t n : Nat) : Prop :=
  ∀ i<10, newColumn s a b (t+1+n+i)=false

theorem Pair.bound (h : Pair s a b t n)
    (he : eastEnd s b t<(run s (t+1)).pos.1) (hq : QuietAfter s a b t n) :
    (run (center (run s (t+1))) (n+10)).pos.1≤1 := by
  have hn := h.positive
  have ha (i : Nat) (hi : i≤10) :
      eastEnd s b (t+1+n+i)=(run s (t+1)).pos.1+1 := by
    induction i with
    | zero =>
      have hc := h.ceiling he (n-1) (by omega)
      rw [show t+1+(n-1)=t+n by omega] at hc
      have hl := h.landing he
      rw [show t+1+n=t+n+1 by omega] at hl
      rw [Nat.add_zero,show t+1+n=t+n+1 by omega,eastEnd,edge]
      unfold eastEnd at hc;omega
    | succ i ih =>
      have hc := ih (by omega)
      have hh := hq i (by omega)
      rw [newColumn,decide_eq_false_iff_not] at hh
      rw [←Nat.add_assoc (t+1+n) i 1,eastEnd,edge]
      unfold eastEnd at hc hh
      omega
  have hx := (head s a b (t+1+n+10)).2
  rw [ha 10 (by decide)] at hx
  rw [center_pos,←run_add,←Nat.add_assoc]
  omega

theorem Pair.positive_case (h : Pair s a b t n)
    (hs : Supported s a b) (hn : n=10 ∨ n=14) (hq : QuietAfter s a b t n)
    (he : eastEnd s b t<(run s (t+1)).pos.1) :
    Pattern (run s (t+1)) n := by
  have hg := h.normal hs he
  unfold Pattern
  rw [arrival,(advance_east he).2]
  have ht : (reads (center (run s (t+1))) n,(run (center (run s (t+1))) n).pos.2)∈
      allowed n ∧ reads (run (center (run s (t+1))) n) 4=suffix := by
    rcases hn with rfl|rfl
    · exact ⟨List.mem_singleton.mpr (Prod.ext hg.ten.1 hg.ten.2),hg.more_ten⟩
    exact ⟨hg.upper (h.bound he hq),hg.more_fourteen⟩
  rw [center_reads,center_pos,center,translate_run] at ht
  have hc : ∀ (v : Point) (s : State), reads (translate v s) 4=reads s 4 := by
    intro v s
    rw [reads,reads]
    exact List.map_congr_left (fun _ _ => translate_readColor _ _ _)
  rw [hc] at ht
  exact ht

theorem Pair.pattern (h : Pair s a b t n) (hs : Supported s a b)
    (hn : n=10 ∨ n=14) (hq : QuietAfter s a b t n) :
    Pattern (run s (t+1)) n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · have hh : eastEnd (rotateState .south s) (-a) t <
        (run (rotateState .south s) (t+1)).pos.1 := by
      rw [(turn_end s a b t).1,rotate_run]
      change _< -(run s (t+1)).pos.1
      omega
    have hq' : QuietAfter (rotateState .south s) (-b) (-a) t n := by
      intro i hi;rw [turn_record];exact hq i hi
    have hm := h.opposite.positive_case hs.opposite hn hq' hh
    rwa [rotate_run,rotated] at hm
  exact h.positive_case hs hn hq he

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.bound
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Pair.pattern
