import MirrorStable
import TiltTests

/-!
Southbound first-passage rectangle [X−2, X+11] in reflected coordinates.
The left halo accounts for a visit from X−2 to X−1. No matching right
halo is charged: the vertical first arrival (in physical coordinates)
precedes a move preserving the south coordinate, and all earlier visits
are already known not to have passed X+11.
-/
namespace LangtonsAnt.Oblique.Mirror
open Tilt EastExcursionReplay

variable {s : State} {X Y d c L W : Int}

def Rectangle (s : State) (X Y : Int) : Prop :=
  ∀ t, X-2 ≤ advance true (run s t).pos → advance true (run s t).pos ≤ X+11 →
    Y ≤ level true (run s t).pos ∧ level true (run s t).pos ≤ Y+12

private theorem through {p q : Point} {dir : Direction}
    (hv : dir.horizontal = false) (hm : move p dir = q)
    (hx : X-1 ≤ advance true q) :
    X-2 ≤ advance true p ∧
      advance true (move q (turn false dir)) = advance true q ∧
      (level true p < level true q ∧ level true q < level true (move q (turn false dir)) ∨
       level true (move q (turn false dir)) < level true q ∧ level true q < level true p) := by
  subst q
  cases dir <;>
    simp [advance,level,weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega

theorem Rectangle.trim (hw : Rectangle s X Y) (ha : Y%2 = axisParity s)
    (h0 : advance true s.pos < X-2)
    (hf : ∀ p, X-2 ≤ advance true p → s.board p = false) :
    Guard X (Y+1) (view true s) := by
  intro t ht hx hx'
  unfold Bounded
  simp only [view_run,view_x,view_weight] at ht hx hx' ⊢
  have hh := hw t (by omega) hx'
  by_cases he : level true (run s t).pos = Y ∨ level true (run s t).pos = Y+12
  · obtain ⟨k,hk,hp,hfirst⟩ := least_witness
      (fun j => (run s j).pos = (run s t).pos) t rfl
    have hwhite : (run s k).board (run s k).pos = false := by
      rw [hp,untouched hfirst]
      exact hf _ (by omega)
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz,run_zero] at hp
      rw [hp] at h0
      omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have hv : (run s (j+1)).dir.horizontal = false := by
      have ha' : level true (run s t).pos % 2 = axisParity s := by omega
      exact edge_axis ha' (o := true) (.inl (by rw [hp]))
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    obtain ⟨hx₀,hx₁,hs⟩ := through hv hm hx
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hl := hw j hx₀ (ht j (by omega))
    have hr := hw (j+1+1) (by rw [hnext,hx₁]; omega) (by rw [hnext,hx₁]; omega)
    rw [hnext] at hr
    omega
  · omega

theorem Rectangle.stable {D : WidthTen.Row → Prop} (tab : Table D)
    (hw : Rectangle s X Y) (ha : Y%2 = axisParity s) (hu : Unbounded s true)
    (h0 : advance true s.pos < X-2)
    (hf : ∀ p, X-2 ≤ advance true p → s.board p = false) :
    Stable (Y+1) (view true s) := by
  apply tab.stable (X := X) _ _ _ (hw.trim ha h0 hf)
  · obtain ⟨j,hj⟩ := hu (X+12)
    exact ⟨j,by rw [view_run,view_x]; omega⟩
  · rw [view_x]; omega
  · intro p hp
    exact view_fresh hf p (by omega)
  · change (Y+1)%2 = axisParity (oppositeView s)
    rw [opposite_axis]
    omega

theorem tilted_rectangle (hd : 0 < d) (hc : 0 ≤ c)
    (hl : L - (Int.gcd (2*d) c : Int) ≤ d*(Y-1) - c*(X-2))
    (hu : d*(Y-1) - c*(X-2) < L)
    (hW : W + 13*c + (Int.gcd (2*d) c : Int) < 14*d)
    (hs : Band s true d c L W) : Rectangle s X Y := by
  intro t hx hx'
  have hb := hs t
  have h₁ := Int.mul_le_mul_of_nonneg_left hx hc
  have h₂ := Int.mul_le_mul_of_nonneg_left hx' hc
  constructor
  · by_cases he : level true (run s t).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  · by_cases he : Y+13 ≤ level true (run s t).pos
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 13] at hh
      rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
      rw [Int.mul_add,Int.mul_comm c 11] at h₂
      omega
    · omega

theorem incompatible (hd : 0 < d) (hc : 0 < c) (hu : Unbounded s true)
    (hs : Band s true d c L W) (hb : Stable Y (view true s)) : False := by
  obtain ⟨T,ht⟩ := hb
  obtain ⟨n,hn⟩ := hu (max (advance true s.pos + T + 1) (max 0 (d*(Y+10)-L+1)))
  have hT : T ≤ n := by
    have := travel s n
    simp only [advance,↓reduceIte] at hn
    omega
  have h := ht (n-T)
  unfold Bounded at h
  rw [← run_add,show T+(n-T)=n by omega,view_run,view_weight] at h
  have hy := Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt hd)
  have hx := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c by omega)
    (show 0 ≤ advance true (run s n).pos by omega)
  rw [Int.one_mul] at hx
  have := hs n
  omega

theorem width {D : WidthTen.Row → Prop} (tab : Table D) (hd : 0 < d) (hc : 0 < c)
    (hf : FiniteSupport s.board) (hu : Unbounded s true) (hs : Band s true d c L W) :
    14*d ≤ W + 13*c + (Int.gcd (2*d) c : Int) := by
  by_cases hw : W + 13*c + (Int.gcd (2*d) c : Int) < 14*d
  · obtain ⟨A,h₀,hf'⟩ := fresh true hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hw' := tilted_rectangle hd (Int.le_of_lt hc) hl hg hw hs
    exact (incompatible hd hc hu hs (hw'.stable tab hY hu (by omega)
      (fun p hp => hf' p (by omega)))).elim
  · omega

#print axioms width
end LangtonsAnt.Oblique.Mirror
