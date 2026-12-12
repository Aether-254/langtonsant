import TripleReplay
import WingGeometry

/-!
Normalize x+3y and 3x+y. A vertical first arrival in a fresh cell
cannot lie on either outermost level: its white turn continues in the
same sign of the projection. Hence 26 consecutive raw levels shrink to
25 with horizontally aligned endpoints.
-/
namespace LangtonsAnt.Oblique
namespace Triple
open Tilt EastExcursionReplay

variable {s : State} {o : Bool} {A L W : Int}

def rank (o : Bool) (p : Point) : Int := 3 * level o p - 2 * advance o p

theorem interior (hs : Band s o 3 2 L W) (hw : W ≤ 25)
    (h0 : advance o s.pos < A) (hf : ∀ p, A ≤ advance o p → s.board p = false)
    {t : Nat} (hx : A ≤ advance o (run s t).pos)
    (hp : rank o (run s t).pos % 2 = axisParity s) :
    L < rank o (run s t).pos ∧ rank o (run s t).pos < L+25 := by
  obtain ⟨k,_,he,hfirst⟩ := least_witness
    (fun j => (run s j).pos = (run s t).pos) t rfl
  have hwhite : (run s k).board (run s k).pos = false := by
    rw [he,untouched hfirst]; exact hf _ hx
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz,run_zero] at he
    rw [he] at h0
    omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have hv : (run s (j+1)).dir.horizontal = false := by
    have ha : level o (run s t).pos % 2 = axisParity s := by unfold rank at hp; omega
    exact edge_axis ha (o := o) (.inl (by rw [he]))
  have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := he
  have hn : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
    change move (run s (j+1)).pos
      (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
    rw [hwhite,he]
  have hl := hs j
  have hu := hs (j+1+1)
  rw [hn,←hm] at hu
  rw [←hm]
  cases o <;> cases hd : (run s (j+1)).dir <;>
    rw [hd] at hv hu <;>
    simp [rank,level,advance,weight,move,turn,Direction.right,Direction.horizontal] at hv hl hu ⊢ <;>
    omega

theorem width (hs : Band s o 3 2 L W) (hf : FiniteSupport s.board)
    (hu : Unbounded s o) : 26 ≤ W := by
  by_cases hw : W ≤ 25
  · obtain ⟨A,h0,hwhite⟩ := fresh o hf
    let C := if L%2 = axisParity s then L+1 else L
    have hp : C%2 = 1-axisParity s := by unfold C axisParity; split <;> omega
    have hn (t : Nat) (hx : A ≤ advance o (run s t).pos) :
        C ≤ rank o (run s t).pos ∧ rank o (run s t).pos ≤ C+24 := by
      have hb := hs t
      by_cases hv : rank o (run s t).pos % 2 = axisParity s
      · have := interior hs hw h0 hwhite hx hv
        unfold C; split <;> omega
      · unfold C rank at *
        split <;> omega
    let R := C - pivot o
    let k := max 0 (A-R+2)
    let X := R+3*k
    let Y := R+2*k
    have hx : A ≤ X-1 := by unfold X k; omega
    have hphase : 3*Y - 2*X = C-pivot o := by unfold X Y R; omega
    have haxis : (Y+1)%2 = axisParity (view o s) := by
      cases o
      · change (Y+1)%2 = axisParity s
        change 3*Y-2*X = C-0 at hphase
        omega
      · change (Y+1)%2 = axisParity (oppositeView s)
        change 3*Y-2*X = C-3 at hphase
        rw [opposite_axis]
        omega
    have hfits (t : Nat) : Fits o X Y (run (view o s) t) := by
      unfold Fits fits
      rw [view_run,view_x,view_weight]
      intro ht
      have hh := hn t (by omega)
      unfold rank at hh
      omega
    have hbound := confined (by rw [view_x]; omega : (view o s).pos.1 < X)
      (view_fresh (fun p hp => hwhite p (by omega))) haxis hfits
    obtain ⟨t,ht⟩ := hu (X+9)
    have := hbound t
    rw [view_run,view_x] at this
    omega
  · omega

end Triple

theorem Tube.ratio_three {s : State} {a b T W : Nat} {B : Int}
    (h : Tube s T a b B W) (hr : a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1)
    (hf : FiniteSupport s.board) : 26 ≤ W := by
  obtain ⟨u,o,L,hf',hu,hs⟩ := Wing.face h (by omega) (by omega) hf
  rw [show max a b = 3 by omega,show Tilt.delta a b = 2 by unfold Tilt.delta; omega] at hs
  have := Triple.width hs hf' hu
  omega

theorem Tube.unscale {s : State} {a b k T W H : Nat} {B : Int}
    (h : Tube s T (a*k) (b*k) B W) (hk : 0 < k) (hw : W < (H+1)*k) :
    Tube s T a b ((B+W)/k-H) H := by
  have hp : 0 < (k:Int) := by omega
  intro j hj
  obtain ⟨hl,hu⟩ := h j hj
  have he : linear (a*k) (b*k) (run s j).pos =
      linear a b (run s j).pos * (k:Int) := by
    simp only [linear,Int.natCast_mul,Int.add_mul,Int.mul_assoc]
    rw [Int.mul_comm (k:Int) (run s j).pos.1,Int.mul_comm (k:Int) (run s j).pos.2]
  rw [he] at hl hu
  have ht := (Int.le_ediv_iff_mul_le hp).mpr hu
  have hb : (B+W)/(k:Int) < linear a b (run s j).pos + H + 1 := by
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    have hn : (W:Int) < (H:Int) * k + k := by
      have hh := Int.ofNat_lt.mpr hw
      simpa only [Int.natCast_mul,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul] using hh
    omega
  omega

theorem Tube.triple_min {s : State} {a b T W : Nat} {B : Int}
    (h : Tube s T a b B W) (ha : 0 < a) (hb : 0 < b) (hr : b = 3*a ∨ a = 3*b)
    (hf : FiniteSupport s.board) : 26*min a b ≤ W := by
  by_cases hw : W < 26*min a b
  · rcases hr with hr|hr
    · have ht : Tube s T (1*a) (3*a) B W := by rw [Nat.one_mul,←hr]; exact h
      have := (ht.unscale ha (H := 25) (by omega)).ratio_three (.inl ⟨rfl,rfl⟩) hf
      omega
    · have ht : Tube s T (3*b) (1*b) B W := by rw [Nat.one_mul,←hr]; exact h
      have := (ht.unscale hb (H := 25) (by omega)).ratio_three (.inr ⟨rfl,rfl⟩) hf
      omega
  · omega

variable {a b W : Nat} {B : Int}

/-- Applies to a cyclic word in the supplied orientation.
No primitivity assumption is made on the drift or the period. -/
theorem consistent_triple_min {P : Nat} {w : Nat → Bool}
    (ha : 0 < a) (hb : 0 < b) (hr : b = 3*a ∨ a = 3*b) (hc : ConsistentWord P w)
    (hv : linear a b (wordDrift P w) = 0)
    (hs : ∀ i, i < P → B ≤ linear a b (wordPos w i) ∧ linear a b (wordPos w i) ≤ B + W) :
    26 * min a b ≤ W := by
  have hp : 0 < P := by
    cases P with
    | zero => exact (hc.2.1 rfl).elim
    | succ n => omega
  suffices ht : Tube (wordRealization P w) 0 a b B W from
    ht.triple_min ha hb hr (wordRealization_finite P w)
  intro t _
  rw [hc.realization_run hp]
  let i := P*(2*P)+t
  change B ≤ linear a b (wordPos (repeatWord P w) i) ∧
    linear a b (wordPos (repeatWord P w) i) ≤ B + W
  have hi := Nat.mod_lt i hp
  have hf : wordPos (repeatWord P w) (i%P) = wordPos w (i%P) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hi))
  rw [repeatWord_position hc.1 i,hf]
  have he := Test.linear_offset a b (wordPos w (i%P)) (wordDrift P w) (i/P)
  rw [hv,Int.mul_zero,Int.add_zero] at he
  rw [show addPoint (wordPos w (i%P)) (scalePoint (wordDrift P w) (i/P : Nat)) =
    Test.offset (wordPos w (i%P)) (wordDrift P w) (i/P) by rfl,he]
  exact hs _ hi

end LangtonsAnt.Oblique
