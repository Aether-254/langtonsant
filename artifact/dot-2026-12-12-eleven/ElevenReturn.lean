import ElevenPair

/-! A successful scan forces a west return with unchanged entry count. -/
namespace LangtonsAnt.Oblique.Eleven.Frame

def count (F : Frame) (s : State) (t : Nat) :=
  ((List.range t).filter fun i =>
    decide ((run s i).pos.1 < F.X ∧ F.X ≤ (run s (i+1)).pos.1)).length

variable {F : Frame} {s : State} {t : Nat}

theorem tick (F : Frame) (s : State) (t : Nat) :
    F.count s (t+1) = F.count s t +
      if (run s t).pos.1 < F.X ∧ F.X ≤ (run s (t+1)).pos.1 then 1 else 0 := by
  unfold count
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases h : (run s t).pos.1 < F.X ∧ F.X ≤ (run s (t+1)).pos.1 <;>
    simp [-run_succ,h]

theorem stay (hx : F.X ≤ (run s t).pos.1) :
    F.count s (t+1) = F.count s t := by
  rw [tick,ite_eq_right (by omega),Nat.add_zero]

theorem back {f b : Nat} {e : Bool} {good : Nat → Bool}
    (hc : ∀ j, F.fits (run s j).pos)
    (hx : F.X ≤ (run s t).pos.1)
    (hd : (run s t).dir = horiz e)
    (hb : F.Tracks (run s t).board b)
    (hf : scan F.q F.wide good f b ((run s t).pos.1-F.X).toNat
      (F.z (run s t).pos).toNat e = true) :
    ∃ u c, t < u ∧ (run s u).pos.1 < F.X ∧ F.count s u = F.count s t ∧
      F.Tracks (run s u).board c ∧ good c = true := by
  induction f generalizing t b e with
  | zero => contradiction
  | succ f ih =>
    let x := ((run s t).pos.1-F.X).toNat
    let z := (F.z (run s t).pos).toNat
    let n := rise e b x z
    let v := vz n z
    let c := bump b x z
    let a := along n c x v
    let w := hz F.q a v
    let r := bump c x v
    have hpair :
        (run s (t+1)).pos.1 = (run s t).pos.1 ∧
        (F.z (run s (t+1)).pos).toNat = v ∧
        (run s (t+2)).dir = horiz a ∧
        (run s (t+2)).pos.1 = (run s t).pos.1 + (if a then 1 else -1) ∧
        (F.z (run s (t+2)).pos).toNat = w ∧
        F.Tracks (run s (t+2)).board r :=
      pair hx (hc t) (hc (t+1)) hb hd
    obtain ⟨hx₁,hv,ha,hx₂,hw,hr⟩ := hpair
    have hcount : F.count s (t+2) = F.count s t :=
      (stay (t := t+1) (by omega : F.X ≤ (run s (t+1)).pos.1)).trans (stay hx)
    have h₁ := legal (hc (t+1))
    have h₂ := legal (hc (t+2))
    rw [hv] at h₁
    rw [hw] at h₂
    change (if bad F.wide v then true else if bad F.wide w then true else
      if a then scan F.q F.wide good f r (x+1) w true
      else if x = 0 then good r else scan F.q F.wide good f r (x-1) w false) = true at hf
    rw [h₁,h₂] at hf
    simp only [Bool.false_eq_true,↓reduceIte] at hf
    have cont (hh : F.X ≤ (run s (t+2)).pos.1)
        (hhf : scan F.q F.wide good f r ((run s (t+2)).pos.1-F.X).toNat w a = true) :
        ∃ u c, t < u ∧ (run s u).pos.1 < F.X ∧ F.count s u = F.count s t ∧
          F.Tracks (run s u).board c ∧ good c = true := by
      rw [←hw] at hhf
      obtain ⟨u,d,hu,hleft,hcost,htrack,hgood⟩ := ih hh ha hr hhf
      exact ⟨u,d,by omega,hleft,hcost.trans hcount,htrack,hgood⟩
    by_cases he : a = true
    · rw [ite_eq_left he] at hf hx₂
      apply cont (by omega)
      rw [he,show ((run s (t+2)).pos.1-F.X).toNat = x+1 by unfold x; omega]
      exact hf
    · rw [ite_eq_right he] at hf hx₂
      by_cases hz : x = 0
      · rw [ite_eq_left hz] at hf
        exact ⟨t+2,r,by omega,by unfold x at hz; omega,hcount,hr,hf⟩
      · rw [ite_eq_right hz] at hf
        apply cont (by unfold x at hz; omega)
        rw [Bool.eq_false_iff.mpr he,
          show ((run s (t+2)).pos.1-F.X).toNat = x-1 by unfold x; omega]
        exact hf

end LangtonsAnt.Oblique.Eleven.Frame
