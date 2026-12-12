import StripFourProject

/-!
# Alternating orientations and local saving estimates

At a fixed cut, upper and lower languages use opposite conventions.
At the next cut, the same change happens by axis parity.
-/

namespace LangtonsAnt.StripFour.Tariff
open StripRow (view view_axis view_step point signed)

variable {X Y : Int} {s : State} {n i : Nat}

def upper (X Y : Int) (s : State) (n : Nat) : Rate :=
  if axisParity s=(X+Y)%2 then rate.walk (word X Y s n)
  else rate.walk ((word X Y s n).map Bool.not)

def lower (X Y : Int) (s : State) (n : Nat) : Rate :=
  if axisParity s=(X+Y)%2 then rate.walk ((word X Y s n).map Bool.not)
  else rate.walk (word X Y s n)

theorem upper_flip (X Y : Int) (s : State) (n : Nat) :
    upper (-X-3) Y (view false false s) n = upper X Y s n := by
  unfold upper
  rw [view_axis,word_flipX,List.map_map,show Bool.not ∘ Bool.not=id by
    funext x; cases x <;> rfl,List.map_id]
  split <;> split <;> first | rfl | unfold axisParity at *; omega

theorem lower_flip (X Y : Int) (s : State) (n : Nat) :
    lower (-X-3) Y (view false false s) n = lower X Y s n := by
  unfold lower
  rw [view_axis,word_flipX,List.map_map,show Bool.not ∘ Bool.not=id by
    funext x; cases x <;> rfl,List.map_id]
  split <;> split <;> first | rfl | unfold axisParity at *; omega

theorem lower_as_upper (X Y : Int) (s : State) (n : Nat) :
    lower X Y s n = upper X (1-Y) (view true true s) n := by
  unfold lower upper
  rw [view_axis,word_flipY]
  split <;> split <;> first | rfl | unfold axisParity at *; omega

theorem time_flipX (Y : Int) (s : State) (n : Nat) :
    time Y (view false false s) n = time Y s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [time,time,view_step,ih]; rfl

theorem time_flipY (Y : Int) (s : State) (n : Nat) :
    time (-Y) (view true true s) n = time Y s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [time,time,view_step,ih]
    simp [view,point,signed]

theorem live_aligned (hb : Band X s n) (ha : axisParity s=(X+Y)%2) (hy : s.pos.2<Y) :
    (rate.walk (word X Y s n)).live=true := by
  have h := accepted hb ha hy
  cases he : word X Y s n with
  | nil => rfl
  | cons x l =>
    rw [he,Trie.accept,Bool.and_eq_true] at h
    exact cover_sound (l:=l) (coverage x) h.2 (tail_accepted hb ha hy he)

theorem upper_live (hb : Band X s n) (hy : s.pos.2<Y) :
    (upper X Y s n).live=true := by
  unfold upper
  split
  · exact live_aligned hb (by assumption) hy
  rw [←word_flipX]
  apply live_aligned hb.flipX _ hy
  rw [view_axis]
  unfold axisParity at *
  omega

theorem lower_live (hb : Band X s n) (hy : Y≤s.pos.2) :
    (lower X Y s n).live=true := by
  rw [lower_as_upper]
  apply upper_live hb.flipY
  change -s.pos.2 < 1-Y
  omega

private theorem row_aligned (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2<Y) (hi : i≤12) :
    (upper X Y s n).fee i + time Y s n ≤ (upper X (Y+1) s n).fee (i-1)+34 := by
  have hl := upper_live hb hy
  have hu := upper_live hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [upper,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  have hp := project hb ha (by intro he; omega)
  unfold Project at hp
  rw [place_below hy] at hp
  exact read_test (hp.low hl hu) hi

theorem row_save (hb : Band X s n) (hy : s.pos.2<Y) (hi : i≤12) :
    (upper X Y s n).fee i + time Y s n ≤ (upper X (Y+1) s n).fee (i-1)+34 := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact row_aligned hb ha hy hi
  rw [←upper_flip,←upper_flip X (Y+1),←time_flipX]
  apply row_aligned hb.flipX _ hy hi
  rw [view_axis]
  unfold axisParity at *
  omega

private theorem center_aligned (hb : Band X s n) (ha : axisParity s=(X+Y)%2)
    (hy : s.pos.2=Y) (hi : i≤12) :
    117 + time Y s n ≤ (lower X Y s n).fee i + (upper X (Y+1) s n).fee (12-i) := by
  have hl := lower_live hb (by omega : Y≤s.pos.2)
  have hu := upper_live hb (by omega : s.pos.2<Y+1)
  have h' : axisParity s≠(X+(Y+1))%2 := by omega
  simp only [upper,lower,ite_eq_left ha,ite_eq_right h'] at hl hu ⊢
  exact read_test (center_test hb ha hy hl hu) hi

theorem center_save (hb : Band X s n) (hy : s.pos.2=Y) (hi : i≤12) :
    117 + time Y s n ≤ (lower X Y s n).fee i + (upper X (Y+1) s n).fee (12-i) := by
  by_cases ha : axisParity s=(X+Y)%2
  · exact center_aligned hb ha hy hi
  rw [←lower_flip,←upper_flip,←time_flipX]
  apply center_aligned hb.flipX _ hy hi
  rw [view_axis]
  unfold axisParity at *
  omega

end LangtonsAnt.StripFour.Tariff
