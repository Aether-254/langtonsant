import MotifReturn

/-! Histories are stored newest first. The finite window is cyclic, so its
length need not be bounded by the period of the word being tested. -/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool} {t : Bool}

def past (t : Bool) (P : Nat) (w : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => fromBelow t w i :: past t P w (prevPhase P i) n

theorem past_length (t : Bool) (P : Nat) (w : Nat → Bool) (i n : Nat) :
    (past t P w i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [past, ih]

theorem past_next (t : Bool) (n : Nat) (h : ConsistentWord P w) (hi : i < P) :
    past t P w (nextPhase P i) (n+1) = upward t w i :: past t P w i n := by
  rw [past, sign_next t h hi, prevPhase_nextPhase hi]

def seen (t : Bool) (P : Nat) (w : Nat → Bool) (i : Nat) : List Bool → Prop
  | [] => True
  | x :: xs => fromBelow t w i = x ∧ seen t P w (prevPhase P i) xs

theorem past_seen (t : Bool) (P : Nat) (w : Nat → Bool) (i n : Nat) :
    seen t P w i (past t P w i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih _⟩

theorem seen_prefix {xs ys : List Bool} (he : seen t P w i (xs ++ ys)) :
    seen t P w i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih => exact ⟨he.1, ih he.2⟩

theorem seen_follows {xs : List Bool} {u : Bool} (h : ConsistentWord P w)
    (hi : i < P) (he : seen t P w i (xs ++ [u])) :
    ∃ a, a < P ∧ sign t (inDir w a) = u ∧ follows t P w a xs.reverse i := by
  induction xs generalizing i with
  | nil => exact ⟨i, hi, (sign_in t w i).trans he.1, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, ha, hs, hf⟩ := ih (prevPhase_lt hi) he.2
    have hb := sign_next t h (prevPhase_lt hi)
    rw [nextPhase_prevPhase hi] at hb
    have hs' := follows_snoc hf x (hb.symm.trans he.1)
    rw [nextPhase_prevPhase hi] at hs'
    exact ⟨a, ha, hs, by rw [List.reverse_cons]; exact hs'⟩

def blockedAt (u x v : Bool) (xs : List Bool) (t : Bool) (d : Direction) :=
  !(sign t d == u) || (closes (moves t d (x::xs)) &&
    (predict t d x == predict t (finalDir t d (x::xs)) v))

def blocked (u x v : Bool) (xs : List Bool) :=
  [false,true].all (fun t =>
    ([.north,.east,.south,.west] : List Direction).all (blockedAt u x v xs t))

def banned : List Bool → Bool
  | [] => false
  | v :: ys =>
    match ys.reverse with
    | u :: x :: xs => blocked u x v xs
    | _ => false

theorem blocked_spec {u x v : Bool} {xs : List Bool} {d : Direction}
    (hb : blocked u x v xs = true) (hs : sign t d = u) :
    closes (moves t d (x::xs)) = true ∧
      predict t d x = predict t (finalDir t d (x::xs)) v := by
  unfold blocked at hb
  have hm : t ∈ [false,true] := by cases t <;> simp
  have hn : d ∈ ([.north,.east,.south,.west] : List Direction) := by cases d <;> simp
  have he := List.all_eq_true.mp (List.all_eq_true.mp hb t hm) d hn
  simpa [blockedAt, hs] using he

theorem not_banned {zs : List Bool} (h : ConsistentWord P w) (hi : i < P)
    (he : seen t P w i zs) : banned zs = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  cases zs with
  | nil => contradiction
  | cons v ys =>
    rw [banned] at hb
    cases hy : ys.reverse with
    | nil => rw [hy] at hb; contradiction
    | cons u zs =>
      rw [hy] at hb
      cases zs with
      | nil => contradiction
      | cons x xs =>
        have heq : ys = (x :: xs).reverse ++ [u] := by
          rw [← List.reverse_reverse ys, hy, List.reverse_cons]
        have hp := prevPhase_lt hi
        have hr := he.2
        rw [heq] at hr
        obtain ⟨a, ha, hs, hf⟩ := seen_follows h hp hr
        rw [List.reverse_reverse] at hf
        obtain ⟨hc, hcol⟩ := blocked_spec hb hs
        have hne := follows_different h ha hp hf hc
        have hv := sign_next t h hp
        rw [nextPhase_prevPhase hi] at hv
        have hv' : upward t w (prevPhase P i) = v := hv.symm.trans he.1
        have hx : upward t w a = x := hf.1
        rw [← hx, predict_read, hx, (follows_spec h ha hf).2.1, ← hv', predict_read] at hcol
        exact hne hcol

def clean (xs : List Bool) : Prop := ∀ ys zs, xs = ys ++ zs → banned ys = false

theorem clean_window (t : Bool) (n : Nat) (h : ConsistentWord P w) (hi : i < P) :
    clean (upward t w i :: past t P w i n) := by
  rw [← past_next t n h hi]
  intro ys zs he
  have hs := past_seen t P w (nextPhase P i) (n+1)
  rw [he] at hs
  exact not_banned h (nextPhase_lt h.pos_period) (seen_prefix hs)

end LangtonsAnt.S120.Motif
