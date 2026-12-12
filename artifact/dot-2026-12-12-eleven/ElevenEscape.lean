import ElevenReturn

/-!
A left-of-cut state preserving an admissible board always gives another
one strictly later, even after spending the final allowed launch.
-/
namespace LangtonsAnt.Oblique.Eleven.Frame
variable {F : Frame} {s : State} {good : Nat → Nat → Bool}

def Ready (F : Frame) (s : State) (good : Nat → Nat → Bool) (t : Nat) :=
  (run s t).pos.1 < F.X ∧ ∃ b, F.Tracks (run s t).board b ∧ good (F.count s t) b = true

theorem later (hs : Safe F.q F.wide good) (ha : F.Aligned s)
    (hc : ∀ t, F.fits (run s t).pos)
    (hn : ∀ t, F.count s t ≤ 11) {t : Nat} (h : F.Ready s good t) :
    ∃ u, t < u ∧ F.Ready s good u := by
  obtain ⟨hx,b,hb,hg⟩ := h
  have ht : F.Tracks (run s (t+1)).board b := hb.left hx
  by_cases hl : (run s (t+1)).pos.1 < F.X
  · refine ⟨t+1,by omega,hl,b,ht,?_⟩
    rw [tick,ite_eq_right (by omega),Nat.add_zero]
    exact hg
  have he := hn (t+1)
  have hf : F.count s (t+1) = F.count s t+1 := by rw [tick,ite_eq_left (by omega)]
  have hmove : move (run s t).pos (run s (t+1)).dir = (run s (t+1)).pos := rfl
  have hx' : (run s (t+1)).pos.1 = F.X ∧ (run s (t+1)).dir = .east := by
    have hpos := congrArg Prod.fst hmove
    cases hd : (run s (t+1)).dir <;> rw [hd] at hpos <;>
      simp only [move] at hpos <;> constructor <;> first | rfl | omega
  have hm : move (run s t).pos .east = (run s (t+1)).pos := by rw [←hx'.2]; exact hmove
  have hp : axisParity s = (weight (run s (t+1)).pos+1)%2 := by
    rw [←axisParity_run s (t+1)]
    unfold axisParity
    rw [hx'.2]
    rfl
  have hz := port ha hp hx'.1 hm (hc (t+1)) (hc t)
  obtain ⟨f,hscan⟩ := hs.2 (F.count s t) b (by omega) hg _ hz
  rw [←hf,show 0 = ((run s (t+1)).pos.1-F.X).toNat by omega] at hscan
  obtain ⟨u,c,hu,hl,hcount,htrack,hgood⟩ :=
    back (e := true) hc (by omega : F.X ≤ (run s (t+1)).pos.1) hx'.2 ht hscan
  exact ⟨u,by omega,hl,c,htrack,by rw [hcount]; exact hgood⟩

theorem impossible (hs : Safe F.q F.wide good) (ha : F.Aligned s)
    (hc : ∀ t, F.fits (run s t).pos)
    (hn : ∀ t, F.count s t ≤ 11)
    (h0 : s.pos.1 < F.X) (hw : ∀ p : Point, F.X ≤ p.1 → s.board p = false)
    (he : ∃ M, ∀ t : Nat, M ≤ t → F.X ≤ (run s t).pos.1) : False := by
  have h (k : Nat) : ∃ t, k ≤ t ∧ F.Ready s good t := by
    induction k with
    | zero =>
      refine ⟨0,Nat.zero_le _,by rw [run_zero]; exact h0,0,?_,hs.1⟩
      intro p hp _
      rw [run_zero,hw p hp]
      simp
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      obtain ⟨u,hu,hr⟩ := later hs ha hc hn hr
      exact ⟨u,by omega,hr⟩
  obtain ⟨M,hm⟩ := he
  obtain ⟨t,ht,hleft,_⟩ := h M
  exact (Int.not_le.mpr hleft) (hm t ht)

end LangtonsAnt.Oblique.Eleven.Frame
