import DwellReturn

/-! A valid potential transition at every state, including time zero. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

variable {t : Bool} {s : State}

def past (t : Bool) (s : State) : Nat → List Bool
  | 0 => []
  | n+1 => Motif.sign t s.dir :: past t (unstep s) n

theorem past_length (t : Bool) (s : State) (n : Nat) : (past t s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [past, ih]

theorem past_next (t : Bool) (s : State) (n : Nat) :
    past t (step s) (n+1) = up t s :: past t s n := by
  rw [past, unstep_step, up]

def seen (t : Bool) (s : State) : List Bool → Prop
  | [] => True
  | x :: xs => Motif.sign t s.dir = x ∧ seen t (unstep s) xs

theorem past_seen (t : Bool) (s : State) (n : Nat) :
    seen t s (past t s n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih _⟩

theorem seen_prefix {xs ys : List Bool} (he : seen t s (xs ++ ys)) :
    seen t s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨he.1, ih he.2⟩

theorem seen_follows {xs : List Bool} {u : Bool} (he : seen t s (xs ++ [u])) :
    ∃ a, Motif.sign t a.dir = u ∧ follows t a xs.reverse s := by
  induction xs generalizing s with
  | nil => exact ⟨s, he.1, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, hs, hf⟩ := ih he.2
    have hx : up t (unstep s) = x := by rw [up, step_unstep]; exact he.1
    have hf' := follows_snoc hf x hx
    rw [step_unstep] at hf'
    exact ⟨a, hs, by rw [List.reverse_cons]; exact hf'⟩

theorem not_banned {zs : List Bool} (he : seen t s zs) : Motif.banned zs = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  cases zs with
  | nil => contradiction
  | cons v ys =>
    rw [Motif.banned] at hb
    cases hy : ys.reverse with
    | nil => rw [hy] at hb; contradiction
    | cons u zs =>
      rw [hy] at hb
      cases zs with
      | nil => contradiction
      | cons x xs =>
        have heq : ys = (x :: xs).reverse ++ [u] := by
          rw [← List.reverse_reverse ys, hy, List.reverse_cons]
        have hr := he.2
        rw [heq] at hr
        obtain ⟨a, hs, hf⟩ := seen_follows hr
        rw [List.reverse_reverse] at hf
        obtain ⟨hc, hcol⟩ := Motif.blocked_spec hb hs
        have hne := follows_different hf hc
        have hv : up t (unstep s) = v := by rw [up, step_unstep]; exact he.1
        have hx : up t a = x := hf.1
        rw [← hx, predict_read, hx, (follows_spec hf).1, ← hv, predict_read] at hcol
        exact hne hcol

theorem clean_window (t : Bool) (s : State) (n : Nat) :
    Motif.clean (up t s :: past t s n) := by
  rw [← past_next]
  intro ys zs he
  have hs := past_seen t (step s) (n+1)
  rw [he] at hs
  exact not_banned (seen_prefix hs)

theorem past_take (t : Bool) (s : State) (n : Nat) :
    (past t s (n+1)).take n = past t s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [past, List.take_succ_cons, ih, past]

def tag (t : Bool) (s : State) := Motif.table.read (past t s 13)

theorem tag_step (t : Bool) (s : State) :
    Motif.base (tag t s) (tag t (step s)) (Motif.sign t s.dir) (up t s) = true := by
  have he := Motif.verify_sound (tail := past t (unstep s) 12)
    (Motif.table_checked (Motif.sign t s.dir) (up t s)) (clean_window t s 13)
    (by simp [past_length])
  unfold tag
  rw [← past_take t (step s) 13, Motif.Trie.read_take _ _ Motif.table_height, past_next]
  exact he

end LangtonsAnt.S120.Dwell
