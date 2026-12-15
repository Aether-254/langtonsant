import WickerRanges

/-!
# Exchanging intervals acts by selecting entire source bits

A unit in the middle row uses its reversed physical address.
Both caps are independent of the payload. Matching boundary
records avoid any divisibility assumption on the cut positions.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 1000000
variable {m l w : Nat} {x y : Feed}

def diagonal (m : Nat) (x : Feed) := weave m x x x

def use (l w : Nat) (f : Nat → Nat) (x y : Feed) : Feed :=
  fun i => if region l w (f i) then y i else x i

theorem diag_len (m : Nat) (x : Feed) : (diagonal m x).length=24*m+32 :=
  weave_len _ _ _ _

theorem exchange (h : l+w≤(diagonal m x).length)
    (g : Guards l w (diagonal m x) (diagonal m y)) :
    splice l w (diagonal m x) (diagonal m y) =
      weave m (use l w startA x y) (use l w (startB m) x y) (use l w (startC m) x y) := by
  have e : (diagonal m x).length=(diagonal m y).length := by rw [diag_len,diag_len]
  apply bit_ext (by rw [splice_len e h,diag_len,weave_len])
  intro t r
  rw [splice_len e h,diag_len] at r
  rcases locate r with ⟨i,a,j,b,rfl⟩|⟨j,b,rfl⟩|⟨i,a,j,b,rfl⟩|⟨j,b,rfl⟩|⟨i,a,j,b,rfl⟩
  · rw [transfer e h g _ _ b,diagonal,diagonal,entryA _ _ _ a b,entryA _ _ _ a b,
        entryA _ _ _ a b,use]
    split <;> rfl
  · rw [splice_at e h,diagonal,diagonal,up_bit _ _ _ _ b,up_bit _ _ _ _ b,up_bit _ _ _ _ b]
    exact ite_self ..
  · rw [transfer e h g _ _ b,diagonal,diagonal,entryB _ _ _ a b,entryB _ _ _ a b,
        entryB _ _ _ a b,use]
    split <;> rfl
  · rw [splice_at e h,diagonal,diagonal,across_bit _ _ _ _ b,across_bit _ _ _ _ b,
        across_bit _ _ _ _ b]
    exact ite_self ..
  rw [transfer e h g _ _ b,diagonal,diagonal,entryC _ _ _ a b,entryC _ _ _ a b,
    entryC _ _ _ a b,use]
  split <;> rfl

theorem lock {a b s t : Bool} (d : a≠b)
    (p : (if s then b else a)=true → (if t then b else a)=true)
    (q : (if s then a else b)=true → (if t then a else b)=true) : s=t := by
  cases a <;> cases b <;> cases s <;> cases t <;> simp_all

#print axioms exchange
#print axioms lock
end LangtonsAnt.Pigment.Wicker
