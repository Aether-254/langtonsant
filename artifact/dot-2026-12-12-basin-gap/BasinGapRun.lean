import BasinGapReverse

/-!
# An arbitrarily far thin ray enforces ballistic translation

A westbound run entirely within a horizontally thin ray cannot turn
back east. Starting P sites above its threshold would therefore
produce P west moves in 2P ticks, contradicting eastward translation.
The vertically thin case already forbids turning back from east.
-/
namespace LangtonsAnt.Basin.Gap
open Spray Ford

variable {s : State} {A : Int} {i P : Nat} {v : Point} {b : Bool}

theorem stride_two (hd : axis s i=true) :
    (run s (i+2)).pos.1=(move (run s i).pos (run s (i+2)).dir).1 := by
  have hh : (run s (i+2)).pos=move (run s (i+1)).pos (run s (i+2)).dir := rfl
  rw [hh]
  cases (run s (i+2)).dir <;> simp only [move,(both hd).2]

theorem Thin.no_west (h : Thin s A true) (hu : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hw : s.pos.1<A) (hx : A+P≤(run s i).pos.1) (hi : (run s i).dir=.west) : False := by
  have hh (k : Nat) (hk : k≤P) : (run s (i+2*k)).dir=.west ∧
      (run s (i+2*k)).pos.1=(run s i).pos.1-k := by
    induction k with
    | zero => exact ⟨hi,by simp⟩
    | succ k ih =>
      obtain ⟨hd,he⟩ := ih (by omega)
      have hw' := h.west (eastward hu hv) hw (by omega : A<(run s (i+2*k)).pos.1) hd
      have ha : axis s (i+2*k)=true := by unfold axis;rw [hd];rfl
      rw [show i+2*k.succ=i+2*k+2 by omega]
      refine ⟨hw',?_⟩
      rw [stride_two ha,hw',move]
      dsimp only
      omega
  have ht := (hh P (Nat.le_refl _)).2
  rw [show i+2*P=i+P+P by omega,(hu _ (Nat.zero_le _)).1] at ht
  dsimp only at ht
  rw [(hu _ (Nat.zero_le _)).1] at ht
  dsimp only at ht
  omega

theorem Thin.next (h : Thin s A b) (hu : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hw : s.pos.1<A) (hx : A+P<(run s i).pos.1) (hi : (run s i).dir=.east) :
    (run s (i+2)).dir=.east := by
  cases b
  · exact h.east (eastward hu hv) hw (by omega) hi
  have ha : axis s i=true := by unfold axis;rw [hi];rfl
  have hd := (both ha).1
  have hs := stride_two ha
  unfold axis at hd
  by_cases ht : (run s (i+2)).dir=.west
  · rw [ht,move] at hs
    dsimp only at hs
    exact False.elim (h.no_west hu hp hv hw (by omega) ht)
  cases hh : (run s (i+2)).dir <;>
    simp only [hh,Direction.horizontal] at hd ht ⊢ <;> first | contradiction | rfl

theorem Thin.forward (h : Thin s A b) (hu : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hw : s.pos.1<A) : ∃ t, Forward s t := by
  obtain ⟨t,_,ht,hd⟩ := arrival (eastward hu hv) (show (run s 0).pos.1<A+P+1 by rw [run_zero];omega)
  refine ⟨t,?_⟩
  intro k
  induction k with
  | zero => exact ⟨hd,by simp⟩
  | succ k ih =>
    have he := h.next hu hp hv hw (by rw [ih.2];omega : A+P<(run s (t+2*k)).pos.1) ih.1
    have ha : axis s (t+2*k)=true := by unfold axis;rw [ih.1];rfl
    rw [show t+2*k.succ=t+2*k+2 by omega]
    refine ⟨he,?_⟩
    rw [stride_two ha,he,move]
    dsimp only
    rw [ih.2]
    omega

end LangtonsAnt.Basin.Gap
