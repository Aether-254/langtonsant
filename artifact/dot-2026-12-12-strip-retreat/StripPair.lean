import StripTile

/-!
# Two successive right excursions cannot both return

Compress the two rows below a horizontal cut in a three-column
strip. If the entire downward log through the cut is RR (each
entry at the rightmost column), the same must hold two rows lower.
The latter conclusion iterates, contradicting the finite path length.
No whiteness assumption or time cutoff is used.
-/

namespace LangtonsAnt.StripTile

private def consume : List Bool → Option (List Bool) → Option (List Bool)
  | [], b => b
  | i::l, some (j::r) => if i = j then consume l (some r) else none
  | _::_, _ => none

private theorem consume_sound {d l : List Bool} {b : Option (List Bool)}
    (h : consume d b = some l) : b = some (d ++ l) := by
  induction d generalizing b with
  | nil => exact h
  | cons i d ih =>
    cases b with
    | none => contradiction
    | some b =>
      cases b with
      | nil => contradiction
      | cons j r =>
        rw [consume] at h
        split at h
        · rename_i he
          rw [he,Option.some.inj (ih h)]
          rfl
        contradiction

/-- Exhausting fuel is a failure. A lateral escape is disallowed by
the strip hypothesis; a top exit with no remaining entries must match
the predicted lower log. Only right entries are being tested. -/
private def pairCheck : Nat → Tile → Nat → Option (List Bool) → Bool
  | 0, _, _, _ => false
  | f+1, t, a, b =>
    if 0 < t.y then
      if a = 0 then b == some [] else pairCheck f (highIn 0 0 t) (a-1) b
    else if t.x < -2 ∨ 0 < t.x then true
    else if t.y < -1 then pairCheck f (lowIn t) a b
    else pairCheck f (play 0 t) a (consume (tickDrop 0 t) b)

private theorem pairCheck_sound {t z : Tile} {v : Bool} {top bot : List Bool}
    {a f : Nat} {b : Option (List Bool)}
    (h : Trace 0 v t z top bot) (hz : 0 < z.y)
    (ha : top = List.replicate a true) (hc : pairCheck f t a b = true) :
    b = some bot := by
  induction h generalizing a b f with
  | @done v t =>
    have : a = 0 := by simpa using (congrArg List.length ha).symm
    cases f with
    | zero => contradiction
    | succ f =>
      rw [pairCheck,ite_eq_left hz,ite_eq_left this] at hc
      exact beq_iff_eq.mp hc
  | @active v t z top bot hx hy ht ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      rw [pairCheck,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega)] at hc
      exact consume_sound (ih hz ha hc)
  | @under v t z top bot hx hy ht ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      rw [pairCheck,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hy] at hc
      exact ih hz ha hc
  | @above v t z top bot x hx hy _ _ ht ih =>
    cases f with
    | zero => contradiction
    | succ f =>
      cases a with
      | zero => contradiction
      | succ a =>
        rw [List.replicate_succ] at ha
        obtain ⟨hh,htop⟩ := List.cons.inj ha
        have he := of_decide_eq_true hh
        subst x
        rw [pairCheck,ite_eq_left hy,ite_eq_right (by omega)] at hc
        exact ih hz htop hc

set_option maxHeartbeats 4000000 in
private theorem checked :
    ∀ m : Fin 64, pairCheck 28 ⟨0,0,.south,m.val⟩ 1 (some [true,true]) = true := by
  decide +kernel

theorem pair_descends {s : State} {n : Nat} {X Y : Int}
    (h : Route 0 X Y s n) (h0 : Y < s.pos.2)
    (hp : drops X Y s n = [true,true]) : drops X (Y-2) s n = [true,true] := by
  let x := s.pos.1-X
  let y := s.pos.2-Y
  obtain ⟨m,hm⟩ := encode (s := s) (hi := 0) (X := X) (Y := Y) (x := x) (y := y)
    (Or.inl rfl) (by unfold x; omega) (by unfold y; omega) rfl (by intro he; contradiction)
  obtain ⟨z,ht,hz⟩ := h.project hm (v := false) (by intro he; contradiction)
  have hy : 0 < y := by unfold y; omega
  have hz' : 0 < z.y := by
    rcases hz with ⟨_,hz⟩|⟨hf,_⟩
    · exact hz
    contradiction
  rw [Int.add_zero,hp] at ht
  have hc : pairCheck 29 ⟨x,y,s.dir,m.val⟩ 2 (some [true,true]) = true := by
    rw [pairCheck,ite_eq_left hy,ite_eq_right (by decide)]
    exact checked m
  exact (Option.some.inj (pairCheck_sound ht hz' (a := 2) rfl hc)).symm

private theorem down_bound (s : State) (n : Nat) :
    s.pos.2 - n ≤ (run s n).pos.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (run s (n+1)).pos = move (run s n).pos (run s (n+1)).dir := rfl
    rw [hp]
    cases (run s (n+1)).dir <;> simp [move] <;> omega

/-- An excursion into y ≤ Y from above cannot be repeated through the
same right-hand entrance in the absence of any intervening left entrance. -/
theorem no_right_pair {s : State} {n : Nat} {X Y : Int}
    (h : Route 0 X Y s n) (h0 : Y < s.pos.2) :
    drops X Y s n ≠ [true,true] := by
  intro hp
  have pairs (j : Nat) : drops X (Y-2*j) s n = [true,true] := by
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      have h' : Route 0 X (Y-2*j) s n := by
        refine ⟨h.height,?_,h.band,?_,by intro he; contradiction⟩
        · rw [h.aligned]
          omega
        · have := h.out rfl; omega
      rw [show Y-2*((j+1:Nat):Int) = Y-2*j-2 by omega]
      exact pair_descends h' (by omega) ih
  have he : drops X (Y-2*(n:Int)) s n = [] := by
    apply drops_empty
    intro j hj
    have := down_bound s j
    left
    omega
  rw [pairs] at he
  contradiction

end LangtonsAnt.StripTile
