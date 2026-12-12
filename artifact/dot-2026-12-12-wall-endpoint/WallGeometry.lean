import WallBlack
import MirrorGeometry

/-!
Localize the pair detector to the possible wall endpoints. This uses an
unconditional rectangle constraint in both directions, not an assumption
on the replay path after it leaves the rectangle.
-/
namespace LangtonsAnt.Oblique.Wall
open Tilt EastExcursionReplay WidthTen DiagonalStrip

variable {s : State} {o : Bool} {cap : Nat} {X Y d c L W : Int}

def Zone (s : State) (o : Bool) (cap : Nat) (X Y : Int) : Prop :=
  ∀ t, X-2 ≤ advance o (run s t).pos → advance o (run s t).pos ≤ X+cap+1 →
    Y ≤ level o (run s t).pos ∧ level o (run s t).pos ≤ Y+12

private theorem through {p q : Point} {dir : Direction}
    (hv : dir.horizontal = false) (hm : move p dir = q)
    (hl : X-1 ≤ advance o q) (hu : advance o q ≤ X+cap) :
    X-2 ≤ advance o p ∧ advance o p ≤ X+cap+1 ∧
    X-2 ≤ advance o (move q (turn false dir)) ∧
    advance o (move q (turn false dir)) ≤ X+cap+1 ∧
    (level o p < level o q ∧ level o q < level o (move q (turn false dir)) ∨
     level o (move q (turn false dir)) < level o q ∧ level o q < level o p) := by
  subst q
  cases o <;> cases dir <;>
    simp [advance,level,weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega

theorem Zone.guard (hw : Zone s o cap X Y) (ha : Y%2 = axisParity s)
    (h0 : advance o s.pos < X-2)
    (hf : ∀ p, X-2 ≤ advance o p → s.board p = false) :
    Guarded X (Y+1) cap (view o s) := by
  intro t hx hx'
  unfold Mirror.Bounded
  simp only [view_run,view_x,view_weight] at hx hx' ⊢
  have hh := hw t (by omega) (by omega)
  by_cases he : level o (run s t).pos = Y ∨ level o (run s t).pos = Y+12
  · obtain ⟨k,_,hp,hfirst⟩ := least_witness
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
      have ha' : level o (run s t).pos % 2 = axisParity s := by omega
      exact edge_axis ha' (o := o) (.inl (by rw [hp]))
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    obtain ⟨hx₀,hx₁,hx₂,hx₃,hs⟩ := through hv hm hx hx'
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hl := hw j hx₀ hx₁
    have hr := hw (j+1+1) (by rw [hnext]; exact hx₂) (by rw [hnext]; exact hx₃)
    rw [hnext] at hr
    omega
  · omega

theorem locked (hd : 0 < d) (hc : 0 < c)
    (hl : L - (Int.gcd (2*d) c : Int) ≤ d*(Y-1) - c*(X-2))
    (hu : d*(Y-1) - c*(X-2) < L)
    (hW : W + ((cap:Int)+3)*c + (Int.gcd (2*d) c : Int) < 14*d)
    (hs : Band s o d c L W) : Zone s o cap X Y := by
  intro t hx hx'
  have hb := hs t
  have h₁ := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
  have h₂ := Int.mul_le_mul_of_nonneg_left hx' (Int.le_of_lt hc)
  constructor
  · by_cases he : level o (run s t).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  · by_cases he : Y+13 ≤ level o (run s t).pos
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      rw [Int.mul_add,Int.mul_comm d 13] at hh
      rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
      rw [Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_comm c (cap:Int)] at h₂
      rw [Int.add_mul] at hW
      omega
    · omega

structure White : Prop where
  bound : ∀ {s : State} {X B : Int}, s.pos.1 < X →
    (∀ p : Point, X ≤ p.1 → s.board p = false) →
    (B+1)%2 = axisParity s → Guarded X B 8 s → EscapesEast s →
    ∃ T, StandardHighwayFrom s T (2,-2)

structure Black : Prop where
  bound : ∀ {s : State} {X B : Int}, s.pos.1 < X →
    (∀ p : Point, X ≤ p.1 → s.board p = true) →
    B%2 = axisParity s → Guarded X B 7 s →
    (∃ j, X+11 < (run s j).pos.1) → Mirror.Stable B s

theorem white_of_safe {D : Row → Prop} {k : Nat} (hr : Roster D) (htm : TimedRight D k)
    (hs : Safe false 8 k D) : White := by
  constructor
  intro s X B hw hf ha hg he
  have hb : CellMask X B s.board 0 := by
    intro p hp _ _
    simp [hf p hp]
  obtain ⟨n,hy,hd,hm⟩ := east_seed hr htm (by decide) hs hw hb ha hg he
  obtain ⟨t,ht⟩ := canonical_seed (s := run s n) rfl hy hd hm
  exact ⟨n+t,standard_of_suffix ht⟩

theorem black_of_safe {D : Row → Prop} {k : Nat} (hr : Mirror.Table D) (htm : Timed D k)
    (hs : Safe true 7 k D) : Black :=
  ⟨fun hw hf ha hg he => south_stable htm hs hr hw hf ha hg he⟩

theorem Black.width (hb : Black) (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (hu : Unbounded s true) (hs : Band s true d c L W) :
    14*d ≤ W + 10*c + (Int.gcd (2*d) c : Int) := by
  by_cases hw : W + 10*c + (Int.gcd (2*d) c : Int) < 14*d
  · obtain ⟨A,h₀,hf'⟩ := fresh true hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hzone := locked (cap := 7) hd hc hl hg hw hs
    have hwhite : ∀ p, X-2 ≤ advance true p → s.board p = false := fun p hp => hf' p (by omega)
    have hguard := hzone.guard hY (by omega) hwhite
    apply False.elim
    apply Mirror.incompatible (Y := Y+1) hd hc hu hs
    apply hb.bound (X := X) _ _ _ hguard
    · obtain ⟨j,hj⟩ := hu (X+12)
      exact ⟨j,by rw [view_run,view_x]; omega⟩
    · rw [view_x]; omega
    · intro p hp
      exact view_fresh hwhite p (by omega)
    · change (Y+1)%2 = axisParity (oppositeView s)
      rw [opposite_axis]
      omega
  · omega

theorem White.width (hw : White) (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (he : EscapesEast s) (hs : Band s false d c L W)
    (hn : ¬EventuallyStandard s) : 14*d ≤ W + 11*c + (Int.gcd (2*d) c : Int) := by
  by_cases hu : W + 11*c + (Int.gcd (2*d) c : Int) < 14*d
  · obtain ⟨A,h₀,hf'⟩ := WhiteBarrier.white_east hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hzone := locked (cap := 8) hd hc hl hg hu hs
    have hguard : Guarded X (Y+1) 8 s :=
      hzone.guard hY (show s.pos.1 < X-2 by omega)
        (fun p hp => hf' p (by change X-2 ≤ p.1 at hp; omega))
    obtain ⟨T,hT⟩ := hw.bound (by omega) (fun p hp => hf' p (by omega)) (by omega) hguard he
    exact (hn ⟨T,_,⟨.inl rfl,.inr rfl⟩,hT⟩).elim
  · omega

#print axioms White.width
#print axioms Black.width
end LangtonsAnt.Oblique.Wall
