import RampStable
import WallGeometry

/-!
The cut starts two columns beyond the phase lock. Trimming removes the
lower edge for all future columns. On top, trimming gives eleven levels
through lip-1; column lip retains its raw twelfth level. A second trim
removes level fourteen through reach using the raw ceiling one column
farther. No restriction is imposed on the rest of the replay.
-/
namespace LangtonsAnt.Oblique.Ramp
open Tilt EastExcursionReplay DiagonalStrip WidthTen

variable {X Y d c W L : Int} {s : State} {o : Bool} {p : Profile} {D : Row → Prop}

theorem floor (ha : Y%2 = axisParity s) (h0 : advance o s.pos < X-2)
    (hf : ∀ q, X-2 ≤ advance o q → s.board q = false)
    (hl : ∀ i, X-2 ≤ advance o (run s i).pos → Y ≤ level o (run s i).pos)
    (t : Nat) (hx : X-1 ≤ advance o (run s t).pos) :
    Y+1 ≤ level o (run s t).pos := by
  have hh := hl t (by omega)
  by_cases he : level o (run s t).pos = Y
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
    have hv := edge_axis (o := o) (t := j+1) ha (.inl (by rw [hp,he]))
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    have through : ∀ {u v : Point} {dir : Direction},
        dir.horizontal = false → move u dir = v → X-1 ≤ advance o v →
        X-2 ≤ advance o u ∧ X-2 ≤ advance o (move v (turn false dir)) ∧
        (level o u < level o v ∨ level o (move v (turn false dir)) < level o v) := by
      intro u v dir hd hm' hx'
      subst v
      cases o <;> cases dir <;>
        simp [advance,level,weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega
    obtain ⟨hx₀,hx₁,hs⟩ := through hv hm hx
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hprev := hl j hx₀
    have hafter := hl (j+1+1) (by rw [hnext]; exact hx₁)
    rw [hnext] at hafter
    omega
  · omega

theorem ceiling {R : Int} (ha : Y%2 = axisParity s) (h0 : advance o s.pos < X-2)
    (hf : ∀ q, X-2 ≤ advance o q → s.board q = false)
    (hr : ∀ i, advance o (run s i).pos ≤ R+1 → level o (run s i).pos ≤ Y+14)
    (t : Nat) (hx : X-2 ≤ advance o (run s t).pos)
    (hu : advance o (run s t).pos ≤ R) : level o (run s t).pos ≤ Y+13 := by
  have hh := hr t (by omega)
  by_cases he : level o (run s t).pos = Y+14
  · obtain ⟨k,_,hp,hfirst⟩ := least_witness
      (fun j => (run s j).pos = (run s t).pos) t rfl
    have hwhite : (run s k).board (run s k).pos = false := by
      rw [hp,untouched hfirst]
      exact hf _ hx
    have hk0 : k ≠ 0 := by
      intro hz
      rw [hz,run_zero] at hp
      rw [hp] at h0
      omega
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have hv := edge_axis (o:=o) (s:=s) (B:=Y+14) (t:=j+1)
      (by omega) (.inl (by rw [hp,he]))
    have hm : move (run s j).pos (run s (j+1)).dir = (run s t).pos := hp
    have through : ∀ {u v : Point} {dir : Direction},
        dir.horizontal = false → move u dir = v → advance o v ≤ R →
        advance o u ≤ R+1 ∧ advance o (move v (turn false dir)) ≤ R+1 ∧
        (level o v < level o u ∨ level o v < level o (move v (turn false dir))) := by
      intro u v dir hd hm' hu'
      subst v
      cases o <;> cases dir <;>
        simp [advance,level,weight,move,Direction.horizontal,turn,Direction.right] at * <;> omega
    obtain ⟨hx₀,hx₁,hs⟩ := through hv hm hu
    have hnext : (run s (j+1+1)).pos = move (run s t).pos (turn false (run s (j+1)).dir) := by
      change move (run s (j+1)).pos
        (turn ((run s (j+1)).board (run s (j+1)).pos) (run s (j+1)).dir) = _
      rw [hwhite,hp]
    have hprev := hr j hx₀
    have hafter := hr (j+1+1) (by rw [hnext]; exact hx₁)
    rw [hnext] at hafter
    omega
  · omega

theorem guard (hp : 2 ≤ p.lip) (hd : 0 < d) (hc : 0 < c)
    (ha : Y%2 = axisParity s) (h0 : advance p.dark s.pos < X-2)
    (hf : ∀ q, X-2 ≤ advance p.dark q → s.board q = false)
    (hl : L - (Int.gcd (2*d) c : Int) ≤ d*(Y-1) - c*(X-2))
    (hu : d*(Y-1) - c*(X-2) < L)
    (h₁ : W + ((p.lip:Int)+2)*c + (Int.gcd (2*d) c : Int) < 14*d)
    (h₂ : W + ((p.reach:Int)+3)*c + (Int.gcd (2*d) c : Int) < 16*d)
    (hs : Band s p.dark d c L W) : Guard p X (Y+1) (view p.dark s) := by
  have zone := Wall.locked (cap:=p.lip-1) hd hc hl hu
    (by rw [show ((p.lip-1:Nat):Int)+3 = (p.lip:Int)+2 by omega]; exact h₁) hs
  have inner := zone.guard ha h0 hf
  have lower (i : Nat) (hx : X-2 ≤ advance p.dark (run s i).pos) :
      Y ≤ level p.dark (run s i).pos := by
    have hb := (hs i).1
    have hx' := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
    by_cases he : level p.dark (run s i).pos ≤ Y-1
    · have hh := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
      omega
    · omega
  refine ⟨fun i hx hu' => inner i hx (by omega),?_⟩
  intro j x hr hx
  have hh := inner j
  simp only [view_run,view_x,view_weight] at hx ⊢
  refine ⟨floor ha h0 hf lower j (by omega),?_⟩
  unfold roof
  split
  · unfold Mirror.Bounded at hh
    simp only [view_run,view_x,view_weight] at hh
    have := hh (by omega) (by omega)
    omega
  split
  next he =>
    have := beq_iff_eq.mp he
    have hzone := zone j (by omega) (by omega)
    omega
  next =>
    have raw (i : Nat) (hx' : advance p.dark (run s i).pos ≤ X+p.reach+1) :
        level p.dark (run s i).pos ≤ Y+14 := by
      have hy := (hs i).2
      by_cases he : Y+15 ≤ level p.dark (run s i).pos
      · have hv := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
        have hz := Int.mul_le_mul_of_nonneg_left hx' (Int.le_of_lt hc)
        rw [Int.mul_add,Int.mul_comm d 15] at hv
        rw [Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_comm c (p.reach:Int)] at hz
        rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
        rw [Int.add_mul] at h₂
        omega
      · omega
    have := ceiling ha h0 hf raw j (by omega) (by omega)
    omega

theorem incompatible (hd : 0 < d) (hc : 0 < c) (he : EscapesEast (view o s))
    (hs : Band s o d c L W) (hu : Stable Y (view o s)) : False := by
  obtain ⟨t,ht⟩ := hu
  obtain ⟨n,hn⟩ := he (max 0 (d*(Y+12)-L))
  have hx := hn (t+n) (by omega)
  have hb := (ht n).2
  rw [←run_add,view_run,view_weight] at hb
  rw [view_run,view_x] at hx
  have hy := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hd)
  have hx' := Int.mul_le_mul_of_nonneg_right (show 1 ≤ c by omega)
    (show 0 ≤ advance o (run s (t+n)).pos by omega)
  rw [Int.one_mul] at hx'
  have := (hs (t+n)).1
  omega

theorem Table.width (hr : Table p D) (hp : 2 ≤ p.lip) (hd : 0 < d) (hc : 0 < c)
    (hf : FiniteSupport s.board) (he : EscapesEast (view p.dark s))
    (hs : Band s p.dark d c L W) :
    14*d ≤ W + ((p.lip:Int)+2)*c + (Int.gcd (2*d) c : Int) ∨
    16*d ≤ W + ((p.reach:Int)+3)*c + (Int.gcd (2*d) c : Int) := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨A,h₀,hf'⟩ := fresh p.dark hf
  obtain ⟨X,Y,hX,hY,hl,hu⟩ := place s A L hd (Int.le_of_lt hc)
  have hw : ∀ q, X-2 ≤ advance p.dark q → s.board q = false := fun q h => hf' q (by omega)
  have hg := guard (p:=p) hp hd hc hY (by omega) hw hl hu (by omega) (by omega) hs
  apply incompatible hd hc he hs (Y:=Y+1)
  apply hr.stable _ _ _ hg he
  · rw [view_x]; omega
  · intro q hq
    exact view_fresh hw q (by omega)
  · cases h : p.dark
    · change (Y+1+1-0)%2 = axisParity s
      omega
    · change (Y+1+1-1)%2 = axisParity (oppositeView s)
      rw [opposite_axis]
      omega

#print axioms guard
#print axioms Table.width
end LangtonsAnt.Oblique.Ramp
