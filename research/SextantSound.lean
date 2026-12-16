import SextantCheck
import SextantCompare
import SextantIndex

/-!
A single valid lane in a parallel test supplies a scalar excursion.
The running total already paid is bounded by that lane's initial
credit plus the common toll along the path taken so far.
-/
namespace LangtonsAnt.Oblique.Flow.Sextant
open Roof

def Transit (C : Credit) : Nat → Nat → Point → Direction → Nat → Prop
  | 0,_,_,_,_ => False
  | f+1,b,p,d,x =>
    above 6 p ∨
    if inside 6 p then
      let i := idx p
      let e := turn (b.testBit i) d
      Transit C f (b ^^^ 2^i) (move p e) e (x+charge true p d e)
    else x ≤ C b

structure Book (C : Credit) : Prop where
  initial : 1 ≤ C 0
  cap : ∀ b, C b ≤ 53
  ports : ∀ b j x : Nat, j < 7 → 0 < x → x ≤ C b →
    if j%2=0 then Transit C 64 b (0,(j:Int)) .east x
    else Transit C 64 b ((j:Int),0) .north x

structure Closed (k : Nat) (T : Bank) : Prop where
  initial : 1 ≤ credit k T 0
  checked : ∀ q, test k T q = true

variable {k f b z c x q : Nat} {p : Point} {d : Direction} {T : Bank}

theorem closed_of_block {n : Nat}
    (h₀ : 1 ≤ credit k T 0) (ht : ∀ q, 2^n ≤ q → T q = 0)
    (h : block (test k T) n 0 = true) : Closed k T := by
  refine ⟨h₀,fun q => ?_⟩
  by_cases hq : q<2^n
  · exact block_at h (Nat.zero_le _) (by omega)
  simp [test,ht q (by omega)]

theorem value_ne {r : Nat} (h : 0 < value z r) : z ≠ 0 := by
  intro he
  rw [he] at h
  simp [value,part] at h

theorem walk_sound (h : walk k T f (b >>> k) p d z c = true)
    (hp : 0 < value z (b % 2^k)) (hx : x ≤ value z (b % 2^k) + c) :
    Transit (credit k T) f b p d x := by
  induction f generalizing b p d z c x with
  | zero => contradiction
  | succ f ih =>
    rw [Transit]
    by_cases ha : above 6 p
    · exact .inl ha
    right
    rw [walk,ite_eq_right (value_ne hp),ite_eq_right ha] at h
    have hr := Nat.mod_lt b (Nat.pow_pos (by decide : 0<2) (n:=k))
    by_cases hi : inside 6 p
    · rw [ite_eq_left hi] at h ⊢
      dsimp only at h ⊢
      by_cases hlow : idx p < k
      · rw [ite_eq_left hlow,Bool.and_eq_true] at h
        obtain ⟨hq,hl,hc⟩ := split_low b hlow
        cases he : b.testBit (idx p)
        · have hv := go_white hlow hr (hc.trans he) z
          apply ih (z:=goWhite k (idx p) z) (c:=c+charge true p d (turn false d))
          · rw [hq];exact h.1
          · rw [hl,hv];exact hp
          rw [hl,hv,←Nat.add_assoc]
          exact Nat.add_le_add_right hx _
        · have hv := go_black hlow hr (hc.trans he) z
          apply ih (z:=goBlack k (idx p) z) (c:=c+charge true p d (turn true d))
          · rw [hq];exact h.2
          · rw [hl,hv];exact hp
          rw [hl,hv,←Nat.add_assoc]
          exact Nat.add_le_add_right hx _
      obtain ⟨hq,hl,hc⟩ := split_high b (Nat.le_of_not_lt hlow)
      rw [ite_eq_right hlow] at h
      rw [hc] at h
      apply ih (z:=z) (c:=c+charge true p d (turn (b.testBit (idx p)) d))
      · rw [hq];exact h
      · rw [hl];exact hp
      rw [hl,←Nat.add_assoc]
      exact Nat.add_le_add_right hx _
    rw [ite_eq_right hi] at h ⊢
    exact Nat.le_trans hx (fits_bound h hr hp)

theorem Closed.book (h : Closed k T) : Book (credit k T) := by
  refine ⟨h.initial,?_,?_⟩
  · intro b
    by_cases hp : 0 < credit k T b
    · unfold credit at hp ⊢
      have he := h.checked (b >>> k)
      rw [test,ite_eq_right (value_ne hp),Bool.and_eq_true] at he
      have hr := Nat.mod_lt b (Nat.pow_pos (by decide : 0<2) (n:=k))
      have hm := fits_bound he.1 hr hp
      rw [value_spread (by decide) hr] at hm
      exact hm
    omega
  intro b j x hj hx hle
  have hp := Nat.lt_of_lt_of_le hx hle
  unfold credit at hp hle
  have hh := h.checked (b >>> k)
  rw [test,ite_eq_right (value_ne hp),Bool.and_eq_true,List.all_eq_true] at hh
  have hs := hh.2 j (List.mem_range.mpr hj)
  rw [launch] at hs
  split at hs <;> rename_i he
  · rw [ite_eq_left he]
    exact walk_sound hs hp hle
  rw [ite_eq_right he]
  exact walk_sound hs hp hle

#print axioms closed_of_block
#print axioms walk_sound
#print axioms Closed.book
end LangtonsAnt.Oblique.Flow.Sextant
